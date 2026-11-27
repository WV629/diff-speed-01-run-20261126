// diff.c — a native (N-API) drop-in for makefun-diff 1.0.0.
//
// Implements exactly the rule in makefun-diff's header: lines split after every
// U+000A (a last line without one is a line too), common prefix then common
// suffix, then Myers's greedy search with deletion-preferred ties and no edge
// pruning, then the makefun-diff patch format (3 context lines, "%" lines for
// lines without a trailing newline).
//
// The search runs on interned line ids (uint32) instead of strings, and stores
// the per-d furthest-x arrays so the edit script is recovered by backtracking
// with the same tie-break the forward search used. Everything works in UTF-16
// code units throughout, so the output is exact for any input. Everything is
// deterministic: the same input always yields the same bytes.

#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdio.h>
#include <node_api.h>

// ---------------------------------------------------------------- utilities

// A buffer of UTF-16 code units.
typedef struct {
  uint16_t *data;
  size_t len;
  size_t cap;
} Buf;

static int buf_reserve(Buf *b, size_t extra) {
  if (b->len + extra > b->cap) {
    size_t nc = b->cap ? b->cap : 4096;
    while (nc < b->len + extra) nc *= 2;
    uint16_t *nd = (uint16_t *)realloc(b->data, nc * sizeof(uint16_t));
    if (!nd) return 0;
    b->data = nd;
    b->cap = nc;
  }
  return 1;
}

static int buf_put(Buf *b, const uint16_t *p, size_t n) {
  if (!buf_reserve(b, n)) return 0;
  memcpy(b->data + b->len, p, n * sizeof(uint16_t));
  b->len += n;
  return 1;
}

static int buf_putc(Buf *b, uint16_t c) { return buf_put(b, &c, 1); }

static int buf_puts(Buf *b, const char *s) {
  while (*s) {
    if (!buf_putc(b, (uint16_t)(unsigned char)*s)) return 0;
    s++;
  }
  return 1;
}

// Print a decimal integer into the buffer.
static int buf_putint(Buf *b, long v) {
  char tmp[32];
  int n = snprintf(tmp, sizeof tmp, "%ld", v);
  if (n <= 0) return 0;
  return buf_puts(b, tmp);
}

// ---------------------------------------------------------------- line interning

// One shared table for both texts: equal lines get the same id.
typedef struct {
  const uint16_t *ptr; // into an input buffer (not owned)
  uint32_t len;        // code units
  uint32_t id;
} InternEntry;

typedef struct {
  InternEntry *slots;
  uint32_t cap;   // power of two
  uint32_t count; // ids assigned so far
} Intern;

static uint64_t line_hash(const uint16_t *p, uint32_t len) {
  // FNV-1a over the code units.
  uint64_t h = 1469598103934665603ULL;
  for (uint32_t i = 0; i < len; i++) {
    h ^= (uint64_t)p[i];
    h *= 1099511628211ULL;
  }
  h ^= (uint64_t)len * 0x9E3779B97F4A7C15ULL;
  return h;
}

static int intern_init(Intern *t, uint32_t cap) {
  t->cap = cap;
  t->count = 0;
  t->slots = (InternEntry *)calloc(cap, sizeof(InternEntry));
  return t->slots != NULL;
}

// Returns the id for the line, adding it when new. Lines are compared exactly.
static uint32_t intern_get(Intern *t, const uint16_t *p, uint32_t len) {
  uint64_t h = line_hash(p, len);
  uint32_t mask = t->cap - 1;
  uint32_t i = (uint32_t)h & mask;
  for (;;) {
    InternEntry *e = &t->slots[i];
    if (e->ptr == NULL) {
      e->ptr = p;
      e->len = len;
      e->id = t->count++;
      return e->id;
    }
    if (e->len == len && memcmp(e->ptr, p, (size_t)len * 2) == 0) return e->id;
    i = (i + 1) & mask;
  }
}

// ---------------------------------------------------------------- tokenize

// Split text (UTF-16 code units) after every U+000A. A last line without a
// newline is a line too; the empty text has no lines.
static uint32_t *tokenize(const uint16_t *text, uint32_t nchars, Intern *in,
                          uint32_t *out_n) {
  uint32_t cap = 1024, n = 0;
  uint32_t *ids = (uint32_t *)malloc(cap * sizeof(uint32_t));
  if (!ids) return NULL;
  uint32_t start = 0;
  for (uint32_t i = 0; i < nchars; i++) {
    if (text[i] == 0x000A) {
      if (n == cap) {
        cap *= 2;
        uint32_t *ni = (uint32_t *)realloc(ids, cap * sizeof(uint32_t));
        if (!ni) { free(ids); return NULL; }
        ids = ni;
      }
      ids[n++] = intern_get(in, text + start, i + 1 - start);
      start = i + 1;
    }
  }
  if (start < nchars) {
    if (n == cap) {
      cap *= 2;
      uint32_t *ni = (uint32_t *)realloc(ids, cap * sizeof(uint32_t));
      if (!ni) { free(ids); return NULL; }
      ids = ni;
    }
    ids[n++] = intern_get(in, text + start, nchars - start);
  }
  *out_n = n;
  return ids;
}

// ---------------------------------------------------------------- Myers search

// The trace stores, for each depth d, the furthest x reached after the
// snake, encoded as x + 2 (0 = the diagonal was never reached; x is -1 when
// no line has been consumed yet). Row d holds 2d+1 entries, and rows are
// allocated one at a time, so growing the trace never copies it. Entries are
// uint16_t while both texts have fewer than 65533 lines (x tops out at
// n - 1, so x + 2 <= n + 1 fits with room), and int32_t otherwise. Both
// widths are stamped out of one body by the macro below, so the search
// logic — candidates, deletion-preferred ties, snake, backtrack — is
// identical in the two cases.

// The edit script of a[0..n) into b[0..m): runs of {kind, count} in order,
// kind 0 = keep, 1 = delete, 2 = insert. Returns the run count, or -1 on error.
// The caller frees *runs_out.
typedef struct { uint8_t kind; uint32_t count; } Run;

static int push_run(Run **rev, size_t *rev_n, size_t *rev_cap,
                    uint8_t kind, uint32_t count) {
  if (count == 0) return 1;
  if (*rev_n == *rev_cap) {
    size_t nc = *rev_cap ? *rev_cap * 2 : 64;
    Run *nr = (Run *)realloc(*rev, nc * sizeof(Run));
    if (!nr) return 0;
    *rev = nr;
    *rev_cap = nc;
  }
  (*rev)[*rev_n].kind = kind;
  (*rev)[*rev_n].count = count;
  (*rev_n)++;
  return 1;
}

#define MYERS_RUNS(ELEM, NAME) \
static int NAME(const uint32_t *a, int32_t n, const uint32_t *b, \
                int32_t m, Run **runs_out) { \
  ELEM **rows = NULL; \
  int32_t rows_cap = 0, rows_n = 0; \
  int32_t D = -1, k_final = 0; \
  int32_t x = -1, y = -1; \
  while (x + 1 < n && y + 1 < m && a[x + 1] == b[y + 1]) { x++; y++; } \
  rows = (ELEM **)malloc(sizeof(ELEM *)); \
  if (!rows) return -1; \
  rows_cap = 1; \
  rows[0] = (ELEM *)malloc(sizeof(ELEM)); \
  if (!rows[0]) { free(rows); return -1; } \
  rows_n = 1; \
  rows[0][0] = (ELEM)(x + 2); \
  if (x + 1 >= n && y + 1 >= m) { D = 0; k_final = 0; } \
  for (int32_t d = 1; D < 0 && d <= n + m; d++) { \
    if (d >= rows_cap) { \
      int32_t nc = rows_cap ? rows_cap * 2 : 64; \
      while (nc <= d) nc *= 2; \
      ELEM **nr = (ELEM **)realloc(rows, (size_t)nc * sizeof(ELEM *)); \
      if (!nr) goto fail; \
      rows = nr; rows_cap = nc; \
    } \
    ELEM *vcur = (ELEM *)malloc((size_t)(2 * d + 1) * sizeof(ELEM)); \
    if (!vcur) goto fail; \
    rows[d] = vcur; \
    rows_n = d + 1; \
    const ELEM * __restrict__ vprev = rows[d - 1]; \
    const int32_t lim = 2 * (d - 1); \
    for (int32_t k = -d; k <= d; k += 2) { \
      const int32_t idx = k + d; \
      const int32_t ri = idx - 2, ai = idx; \
      const int32_t rm = (ri >= 0) ? vprev[ri] : 0; \
      const int32_t ad = (ai <= lim) ? vprev[ai] : 0; \
      const int can_rm = rm != 0 && rm - 1 < n; \
      const int can_ad = ad != 0 && (ad - 2) - k < m; \
      if (!can_rm && !can_ad) { vcur[idx] = 0; continue; } \
      const int32_t by_del = can_rm ? rm - 1 : -2; \
      const int32_t by_ins = can_ad ? ad - 2 : -2; \
      if (by_del >= by_ins) x = by_del; \
      else x = by_ins; \
      y = x - k; \
      while (x + 1 < n && y + 1 < m && a[x + 1] == b[y + 1]) { x++; y++; } \
      vcur[idx] = (ELEM)(x + 2); \
      if (x + 1 >= n && y + 1 >= m) { D = d; k_final = k; break; } \
    } \
  } \
  if (D < 0) goto fail; \
  { \
    Run *rev = NULL; \
    size_t rev_n = 0, rev_cap = 0; \
    int ok = 1; \
    x = (int32_t)rows[D][k_final] - 2; \
    int32_t k = k_final; \
    for (int32_t d = D; ok && d >= 1; d--) { \
      const ELEM *row = rows[d - 1]; \
      int32_t ki = (k - 1) + (d - 1); \
      int32_t kj = (k + 1) + (d - 1); \
      int32_t rm = (ki >= 0 && ki <= 2 * (d - 1)) ? row[ki] : 0; \
      int32_t ad = (kj >= 0 && kj <= 2 * (d - 1)) ? row[kj] : 0; \
      int can_rm = rm != 0 && rm - 1 < n; \
      int can_ad = ad != 0 && (ad - 2) - k < m; \
      int32_t by_del = can_rm ? rm - 1 : -2; \
      int32_t by_ins = can_ad ? ad - 2 : -2; \
      int32_t x_start; \
      uint8_t op; \
      int32_t prev_k; \
      if (by_del >= by_ins) { x_start = by_del; op = 1; prev_k = k - 1; } \
      else { x_start = by_ins; op = 2; prev_k = k + 1; } \
      if (!push_run(&rev, &rev_n, &rev_cap, 0, (uint32_t)(x - x_start))) ok = 0; \
      if (ok && !push_run(&rev, &rev_n, &rev_cap, op, 1)) ok = 0; \
      x = (prev_k == k - 1) ? rm - 2 : ad - 2; \
      k = prev_k; \
    } \
    if (ok && !push_run(&rev, &rev_n, &rev_cap, 0, (uint32_t)(x + 1))) ok = 0; \
    Run *runs = NULL; \
    int32_t rn = 0; \
    if (ok) { \
      runs = (Run *)malloc((rev_n ? rev_n : 1) * sizeof(Run)); \
      if (!runs) ok = 0; \
    } \
    if (ok) { \
      for (size_t i = rev_n; i-- > 0;) { \
        if (rn > 0 && runs[rn - 1].kind == rev[i].kind) runs[rn - 1].count += rev[i].count; \
        else { runs[rn].kind = rev[i].kind; runs[rn].count = rev[i].count; rn++; } \
      } \
    } \
    free(rev); \
    for (int32_t i = 0; i < rows_n; i++) free(rows[i]); \
    free(rows); \
    if (!ok) { free(runs); return -1; } \
    *runs_out = runs; \
    return rn; \
  } \
fail: \
  if (rows) { for (int32_t i = 0; i < rows_n; i++) free(rows[i]); free(rows); } \
  return -1; \
}

MYERS_RUNS(uint16_t, myers_runs_u16)
MYERS_RUNS(int32_t, myers_runs_i32)

static int myers_runs(const uint32_t *a, int32_t n, const uint32_t *b,
                      int32_t m, Run **runs_out) {
  if (n < 65533 && m < 65533) return myers_runs_u16(a, n, b, m, runs_out);
  return myers_runs_i32(a, n, b, m, runs_out);
}

// ---------------------------------------------------------------- the patch

// One line as the patch writes it: op, the line, and "%" on a line of its own
// when the line ends its text without a newline.
static int write_line(Buf *out, uint16_t op, const uint16_t *line, uint32_t len) {
  if (!buf_putc(out, op)) return 0;
  if (!buf_put(out, line, len)) return 0;
  if (len == 0 || line[len - 1] != 0x000A) {
    if (!buf_puts(out, "\n%\n")) return 0;
  }
  return 1;
}

// How many lines the rule sees in a text: one after every U+000A, plus a
// last line without one; the empty text has none.
static uint32_t count_lines(const uint16_t *text, uint32_t nchars) {
  uint32_t n = 0;
  for (uint32_t i = 0; i < nchars; i++) if (text[i] == 0x000A) n++;
  if (nchars > 0 && text[nchars - 1] != 0x000A) n++;
  return n;
}

// The whole patch, written to `out` as UTF-16 code units. Returns 0 on error.
static int diff_patch(const uint16_t *old_text, uint32_t old_nchars,
                      const uint16_t *new_text, uint32_t new_nchars,
                      Buf *out) {
  Intern in;
  // Size the table from the line count. Distinct lines are at most the
  // total lines, and the table must never fill: intern_get probes forever
  // for an empty slot when none is left. Keep the load at or below one half.
  // (The practice cases already carry ~16k-23k distinct lines per text, so
  // the old fixed 2^15 slots sat close to the edge; a text of 66k unique
  // lines hung the entry outright.)
  uint32_t total_lines = count_lines(old_text, old_nchars) + count_lines(new_text, new_nchars);
  uint32_t cap = 1u << 15;
  while ((uint64_t)cap < (uint64_t)total_lines * 2) cap <<= 1;
  if (!intern_init(&in, cap)) return 0;
  uint32_t n = 0, m = 0;
  uint32_t *a = tokenize(old_text, old_nchars, &in, &n);
  uint32_t *b = tokenize(new_text, new_nchars, &in, &m);
  if (!a || !b) { free(a); free(b); free(in.slots); return 0; }

  // Keep each line's span for output.
  typedef struct { const uint16_t *ptr; uint32_t len; } Span;
  Span *sa = (Span *)malloc((n ? n : 1) * sizeof(Span));
  Span *sb = (Span *)malloc((m ? m : 1) * sizeof(Span));
  if (!sa || !sb) { free(sa); free(sb); free(a); free(b); free(in.slots); return 0; }
  {
    uint32_t start = 0, li = 0;
    for (uint32_t i = 0; i < old_nchars; i++) {
      if (old_text[i] == 0x000A) { sa[li].ptr = old_text + start; sa[li].len = i + 1 - start; li++; start = i + 1; }
    }
    if (start < old_nchars) { sa[li].ptr = old_text + start; sa[li].len = old_nchars - start; li++; }
  }
  {
    uint32_t start = 0, li = 0;
    for (uint32_t i = 0; i < new_nchars; i++) {
      if (new_text[i] == 0x000A) { sb[li].ptr = new_text + start; sb[li].len = i + 1 - start; li++; start = i + 1; }
    }
    if (start < new_nchars) { sb[li].ptr = new_text + start; sb[li].len = new_nchars - start; li++; }
  }

  // Common prefix, then common suffix of what is left.
  int32_t prefix = 0;
  while (prefix < (int32_t)n && prefix < (int32_t)m && a[prefix] == b[prefix]) prefix++;
  int32_t suffix = 0;
  while (suffix < (int32_t)n - prefix && suffix < (int32_t)m - prefix &&
         a[n - 1 - suffix] == b[m - 1 - suffix]) suffix++;

  Run *mid = NULL;
  int32_t mid_n = myers_runs(a + prefix, (int32_t)n - prefix - suffix,
                              b + prefix, (int32_t)m - prefix - suffix, &mid);
  if (mid_n < 0) { free(sa); free(sb); free(a); free(b); free(in.slots); return 0; }

  // Full run list: prefix keep, middle runs, suffix keep.
  Run *runs = (Run *)malloc((mid_n + 2) * sizeof(Run));
  if (!runs) { free(mid); free(sa); free(sb); free(a); free(b); free(in.slots); return 0; }
  int32_t rn = 0;
  if (prefix > 0) { runs[rn].kind = 0; runs[rn].count = (uint32_t)prefix; rn++; }
  for (int32_t i = 0; i < mid_n; i++) runs[rn++] = mid[i];
  if (suffix > 0) {
    if (rn > 0 && runs[rn - 1].kind == 0) runs[rn - 1].count += (uint32_t)suffix;
    else { runs[rn].kind = 0; runs[rn].count = (uint32_t)suffix; rn++; }
  }
  free(mid);

  // Change runs: stretches of deletions/insertions between kept lines.
  typedef struct { int32_t o, p, dels, ins; } Change;
  Change *changes = (Change *)malloc(((size_t)rn + 1) * sizeof(Change));
  if (!changes) { free(runs); free(sa); free(sb); free(a); free(b); free(in.slots); return 0; }
  int32_t cn = 0;
  int32_t o = 0, p = 0, deleted = 0, inserted = 0;
  for (int32_t i = 0; i < rn; i++) {
    Run *r = &runs[i];
    if (r->kind == 0) { o += (int32_t)r->count; p += (int32_t)r->count; continue; }
    Change *c = cn > 0 ? &changes[cn - 1] : NULL;
    if (c == NULL || c->o + c->dels != o || c->p + c->ins != p) {
      c = &changes[cn++];
      c->o = o; c->p = p; c->dels = 0; c->ins = 0;
    }
    if (r->kind == 1) { c->dels += (int32_t)r->count; o += (int32_t)r->count; deleted += (int32_t)r->count; }
    else { c->ins += (int32_t)r->count; p += (int32_t)r->count; inserted += (int32_t)r->count; }
  }
  free(runs);

  // Hunks: change runs at most 6 kept lines apart share one.
  // hstart[h] = index of the first change of hunk h; hstart[hn] = cn.
  int32_t *hstart = (int32_t *)malloc(((size_t)cn + 1) * sizeof(int32_t));
  if (!hstart) { free(changes); free(sa); free(sb); free(a); free(b); free(in.slots); return 0; }
  int32_t hn = 0;
  int32_t cur_last = -1;
  for (int32_t i = 0; i < cn; i++) {
    if (hn == 0) { hstart[hn++] = i; cur_last = i; continue; }
    if (changes[i].o - (changes[cur_last].o + changes[cur_last].dels) <= 6) { cur_last = i; continue; }
    hstart[hn++] = i;
    cur_last = i;
  }
  hstart[hn] = cn;

  int ok = 1;
  if (!buf_puts(out, "makefun-diff/1 old=")) ok = 0;
  if (ok && !buf_putint(out, n)) ok = 0;
  if (ok && !buf_puts(out, " new=")) ok = 0;
  if (ok && !buf_putint(out, m)) ok = 0;
  if (ok && !buf_puts(out, " hunks=")) ok = 0;
  if (ok && !buf_putint(out, hn)) ok = 0;
  if (ok && !buf_puts(out, " deleted=")) ok = 0;
  if (ok && !buf_putint(out, deleted)) ok = 0;
  if (ok && !buf_puts(out, " inserted=")) ok = 0;
  if (ok && !buf_putint(out, inserted)) ok = 0;
  if (ok && !buf_putc(out, '\n')) ok = 0;

  for (int32_t h = 0; ok && h < hn; h++) {
    Change *first = &changes[hstart[h]];
    Change *last = &changes[hstart[h + 1] - 1];
    int32_t old_start = first->o - 3 > 0 ? first->o - 3 : 0;
    int32_t new_start = first->p - (first->o - old_start);
    int32_t after = 3;
    if (after > (int32_t)n - (last->o + last->dels)) after = (int32_t)n - (last->o + last->dels);
    int32_t old_end = last->o + last->dels + after;
    int32_t new_end = last->p + last->ins + after;
    if (!buf_puts(out, "@ ")) ok = 0;
    if (ok && !buf_putint(out, old_start + 1)) ok = 0;
    if (ok && !buf_putc(out, ' ')) ok = 0;
    if (ok && !buf_putint(out, old_end - old_start)) ok = 0;
    if (ok && !buf_putc(out, ' ')) ok = 0;
    if (ok && !buf_putint(out, new_start + 1)) ok = 0;
    if (ok && !buf_putc(out, ' ')) ok = 0;
    if (ok && !buf_putint(out, new_end - new_start)) ok = 0;
    if (ok && !buf_putc(out, '\n')) ok = 0;
    int32_t at = old_start;
    for (int32_t ci = hstart[h]; ok && ci < hstart[h + 1]; ci++) {
      Change *c = &changes[ci];
      for (; ok && at < c->o; at++) if (!write_line(out, '=', sa[at].ptr, sa[at].len)) ok = 0;
      for (int32_t i = 0; ok && i < c->dels; i++) if (!write_line(out, '-', sa[c->o + i].ptr, sa[c->o + i].len)) ok = 0;
      for (int32_t i = 0; ok && i < c->ins; i++) if (!write_line(out, '+', sb[c->p + i].ptr, sb[c->p + i].len)) ok = 0;
      at = c->o + c->dels;
    }
    for (; ok && at < old_end; at++) if (!write_line(out, '=', sa[at].ptr, sa[at].len)) ok = 0;
  }

  free(hstart);
  free(changes);
  free(sa);
  free(sb);
  free(a);
  free(b);
  free(in.slots);
  return ok;
}

// ---------------------------------------------------------------- N-API glue

static napi_value diff_patch_js(napi_env env, napi_callback_info info) {
  size_t argc = 2;
  napi_value argv[2];
  if (napi_get_cb_info(env, info, &argc, argv, NULL, NULL) != napi_ok || argc < 2) {
    napi_throw_type_error(env, NULL, "diffPatch(old, new): two strings");
    return NULL;
  }
  size_t old_len = 0, new_len = 0;
  if (napi_get_value_string_utf16(env, argv[0], NULL, 0, &old_len) != napi_ok ||
      napi_get_value_string_utf16(env, argv[1], NULL, 0, &new_len) != napi_ok) {
    napi_throw_type_error(env, NULL, "diffPatch(old, new): two strings");
    return NULL;
  }
  uint16_t *old_buf = (uint16_t *)malloc((old_len + 1) * sizeof(uint16_t));
  uint16_t *new_buf = (uint16_t *)malloc((new_len + 1) * sizeof(uint16_t));
  if (!old_buf || !new_buf) {
    free(old_buf); free(new_buf);
    napi_throw_error(env, NULL, "diffPatch: out of memory");
    return NULL;
  }
  size_t got_old = 0, got_new = 0;
  napi_get_value_string_utf16(env, argv[0], old_buf, old_len + 1, &got_old);
  napi_get_value_string_utf16(env, argv[1], new_buf, new_len + 1, &got_new);

  Buf out = {NULL, 0, 0};
  int ok = diff_patch(old_buf, (uint32_t)got_old, new_buf, (uint32_t)got_new, &out);
  free(old_buf);
  free(new_buf);
  if (!ok) {
    free(out.data);
    napi_throw_error(env, NULL, "diffPatch: failed");
    return NULL;
  }
  napi_value result = NULL;
  napi_status st = napi_create_string_utf16(env, out.data, out.len, &result);
  free(out.data);
  if (st != napi_ok) {
    napi_throw_error(env, NULL, "diffPatch: result is not a string");
    return NULL;
  }
  return result;
}

NAPI_MODULE_INIT() {
  napi_value fn = NULL;
  if (napi_create_function(env, "diffPatch", NAPI_AUTO_LENGTH, diff_patch_js, NULL, &fn) != napi_ok) return NULL;
  if (napi_set_named_property(env, exports, "diffPatch", fn) != napi_ok) return NULL;
  return exports;
}
