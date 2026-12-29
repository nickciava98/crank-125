/* C port of crank125_new.py (same conventions; see DEFINIZIONI-USATE.md).
   crank125_c enum N HI LO OUT   partitions of N with first part in [LO,HI], reverse lex order
   crank125_c file N IN OUT      one partition per line
   crank125_c stats N HI LO OUT  like enum, but writes per-partition extra info (debug) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "theta_inv.h"

#define MAXN 400
#define MAXS 64

static long fdiv(long a, long b) { long q = a / b; if ((a % b != 0) && ((a < 0) != (b < 0))) q--; return q; }
static int md5(long a) { long r = a % 5; return (int)(r < 0 ? r + 5 : r); }
static int inv5(int a) { static const int t[5] = {0, 1, 3, 2, 4}; return t[md5(a)]; }

static long count_res(long len, long a) {
    long a1 = md5(a - 1) + 1;
    return len < a1 ? 0 : (len - a1) / 5 + 1;
}

static int gks_crank(const long *c) { return md5(4 * c[0] + c[1] + c[3] + 4 * c[4]); }

static void theta_apply(int i, const long *mm, long *out) {
    for (int r = 0; r < 5; r++) {
        long v = THCOEF[i][r][4];
        for (int k = 0; k < 4; k++) v += THCOEF[i][r][k] * mm[k];
        out[r] = v;
    }
}

static void gamma_map(const long *c, long *res) {
    int i = md5(2 * gks_crank(c));
    const int *sel; const long (*adj)[4]; long d;
    switch (i) {
    case 0: sel = THSEL0; adj = THADJ0; d = THDET0; break;
    case 1: sel = THSEL1; adj = THADJ1; d = THDET1; break;
    case 2: sel = THSEL2; adj = THADJ2; d = THDET2; break;
    case 3: sel = THSEL3; adj = THADJ3; d = THDET3; break;
    default: sel = THSEL4; adj = THADJ4; d = THDET4; break;
    }
    long rhs[4], mm[4], chk[5];
    for (int k = 0; k < 4; k++) rhs[k] = c[sel[k]] - THCOEF[i][sel[k]][4];
    for (int r = 0; r < 4; r++) {
        long v = 0;
        for (int k = 0; k < 4; k++) v += adj[r][k] * rhs[k];
        if (v % d) { fprintf(stderr, "gamma: not integral\n"); exit(2); }
        mm[r] = v / d;
    }
    theta_apply(i, mm, chk);
    for (int r = 0; r < 5; r++) if (chk[r] != c[r]) { fprintf(stderr, "gamma: check failed\n"); exit(2); }
    res[0] = -(mm[0] + mm[1] + mm[2] + mm[3]);
    for (int k = 0; k < 4; k++) res[k + 1] = mm[k];
}

/* abacus with 5*ceil(l/5) beads: charges, and quotient as multiplicities mult[size][runner] */
typedef struct { int maxs; int mult[MAXS + 1][5]; long size[5]; } Quot;

static void abacus(const int *lam, int ell, long *charges, Quot *q) {
    int nb = 5 * ((ell + 4) / 5);
    long lv[5][MAXN + 5]; int cnt[5] = {0, 0, 0, 0, 0};
    for (int j = 1; j <= nb; j++) {
        long part = j <= ell ? lam[j - 1] : 0;
        long p = part - j + nb;
        int r = (int)(p % 5);
        lv[r][cnt[r]++] = p / 5;  /* decreasing in j, so levels are already in decreasing order */
    }
    memset(q->mult, 0, sizeof(int) * 5 * (q->maxs + 1));  /* rows above maxs are always zero */
    q->maxs = 0;
    for (int i = 0; i < 5; i++) {
        charges[i] = cnt[i] - nb / 5;
        q->size[i] = 0;
    }
    for (int i = 0; i < 5; i++) {
        for (int k = 0; k < cnt[i]; k++) {
            long x = lv[i][k] - (cnt[i] - 1 - k);
            if (x > 0) {
                if (x > MAXS) { fprintf(stderr, "MAXS\n"); exit(2); }
                q->mult[x][i]++;
                q->size[i] += x;
                if (x > q->maxs) q->maxs = (int)x;
            }
        }
    }
}

static int qmom(const long *x) { long s = 0; for (int i = 0; i < 5; i++) s += (long)i * i * x[i]; return md5(s); }

/* element of A_0 represented by multiplicities mult[size][5] */
typedef struct { int maxs; int mult[MAXS + 1][5]; } Elt;

static void elt_canon(Elt *e) {
    long w = 0, b = 0;
    for (int s = 1; s <= e->maxs; s++)
        for (int i = 0; i < 5; i++) { w += (long)s * e->mult[s][i]; b += (long)i * s * e->mult[s][i]; }
    int c = md5(md5(b) * inv5(md5(w)));
    if (!c) return;
    for (int s = 1; s <= e->maxs; s++) {
        int v[5];
        for (int i = 0; i < 5; i++) v[i] = e->mult[s][(i + c) % 5];
        memcpy(e->mult[s], v, sizeof(v));
    }
}

/* lexicographic order of (Q_0,...,Q_4), each Q_i as non-increasing tuple (Python tuple semantics) */
static int elt_cmp(const Elt *a, const Elt *b) {
    int maxs = a->maxs > b->maxs ? a->maxs : b->maxs;
    for (int i = 0; i < 5; i++) {
        int sa = maxs, sb = maxs, ra = 0, rb = 0;
        while (1) {
            while (ra == 0 && sa >= 1) { ra = sa <= a->maxs ? a->mult[sa][i] : 0; if (!ra) sa--; }
            while (rb == 0 && sb >= 1) { rb = sb <= b->maxs ? b->mult[sb][i] : 0; if (!rb) sb--; }
            int ea = (sa < 1), eb = (sb < 1);
            if (ea && eb) break;
            if (ea) return -1;
            if (eb) return 1;
            if (sa != sb) return sa > sb ? 1 : -1;
            ra--; rb--;
            if (!ra) sa--;
            if (!rb) sb--;
        }
    }
    return 0;
}

static int is_tsize(const int *v) {
    int mn = v[0], mx = v[0];
    for (int i = 1; i < 5; i++) { if (v[i] < mn) mn = v[i]; if (v[i] > mx) mx = v[i]; }
    return mn != mx;
}

static int g_piece = -1;
static int t125(const long *kc, const Elt *x) {
    int ts[MAXS + 1], nts = 0;
    for (int s = 1; s <= x->maxs; s++) if (is_tsize(x->mult[s])) ts[nts++] = s;
    g_piece = nts >= 2 ? 0 : 1;
    if (nts >= 2) {
        static Elt orb[6];
        orb[0] = *x;
        int s0 = ts[0];
        for (int k = 1; k <= 5; k++) {
            orb[k] = orb[k - 1];
            int v[5];
            for (int i = 0; i < 5; i++) v[i] = orb[k - 1].mult[s0][(i + 4) % 5];
            memcpy(orb[k].mult[s0], v, sizeof(v));
            elt_canon(&orb[k]);
        }
        if (elt_cmp(&orb[5], &orb[0]) != 0) { fprintf(stderr, "orbit not of length 5\n"); exit(2); }
        int r = 0;
        for (int k = 1; k < 5; k++) {
            int c = elt_cmp(&orb[k], &orb[r]);
            if (c == 0) { fprintf(stderr, "orbit not free\n"); exit(2); }
            if (c < 0) r = k;
        }
        return md5(-r);
    }
    if (nts != 1) { fprintf(stderr, "A0 element with empty T\n"); exit(2); }
    const int *v = x->mult[ts[0]];
    int mn = v[0];
    for (int i = 1; i < 5; i++) if (v[i] < mn) mn = v[i];
    long m[5]; long sm = 0;
    for (int i = 0; i < 5; i++) { m[i] = v[i] - mn; sm += i * m[i]; }
    if (md5(sm)) { fprintf(stderr, "necklace rep not canonical\n"); exit(2); }
    return md5(qmom(kc) + qmom(m));
}

static int tB(const long *kc2, const Quot *q, int M) {
    int constant = 1;
    for (int s = 1; s <= q->maxs && constant; s++)
        for (int i = 1; i < 5; i++) if (q->mult[s][i] != q->mult[s][0]) { constant = 0; break; }
    g_piece = constant ? 3 : 2;
    if (!constant) {
        Elt e; e.maxs = q->maxs;
        memcpy(e.mult, q->mult, sizeof(int) * 5 * (q->maxs + 1));
        /* smallest component: compare components pairwise via single-component Elt trick */
        int best = 0;
        for (int i = 1; i < 5; i++) {
            /* compare component i with component best */
            Elt a, b; a.maxs = b.maxs = e.maxs;
            memset(a.mult, 0, sizeof(int) * 5 * (e.maxs + 1));
            memset(b.mult, 0, sizeof(int) * 5 * (e.maxs + 1));
            for (int s = 1; s <= e.maxs; s++) { a.mult[s][0] = e.mult[s][i]; b.mult[s][0] = e.mult[s][best]; }
            if (elt_cmp(&a, &b) < 0) best = i;
        }
        int k = 0, sidx = 0;
        for (int i = 0; i < 5; i++) {
            int eq = 1;
            for (int s = 1; s <= e.maxs; s++) if (e.mult[s][i] != e.mult[s][best]) { eq = 0; break; }
            if (eq) { k++; sidx += i; }
        }
        return md5(inv5(k) * sidx);
    }
    int R[MAXN], rl = 0;
    for (int s = q->maxs; s >= 1; s--) for (int k = 0; k < q->mult[s][0]; k++) R[rl++] = s;
    long rc[5]; static Quot dummy;
    abacus(R, rl, rc, &dummy);
    const int *f = FBC[M % 5];
    long v = f[8];
    for (int k = 0; k < 4; k++) v += f[k] * kc2[k + 1] + f[4 + k] * rc[k + 1];
    return md5(v);
}

static int g_dbg = 0;
static long g_hist[5][5][4][5];
static long g_sigma_tot = 0, g_sigma_bad1 = 0, g_sigma_bad2 = 0;

static unsigned char crank125(const int *lam, int ell, int n) {
    long r[5] = {0, 0, 0, 0, 0};
    for (int j = 1; j <= ell; j++) for (int k = 0; k < 5; k++) r[k] += count_res(lam[j - 1], j + k);
    long c1 = 2 * r[1] - r[2] + r[3] - 2 * r[4];
    long s = r[0];
    for (int i = 0; i < 5; i++) s -= r[i] * r[i] - r[i] * r[(i + 1) % 5];
    long g2;
    if (md5(s) == 0) g2 = r[2] - r[3];
    else {
        long d[5] = {0, 0, 0, 0, 0}; g2 = 0;
        for (int j = 1; j <= ell; j++) { long x = lam[j - 1] - j; g2 += x * fdiv(x, 5); d[md5(x)]++; }
        for (int i = 1; i < 5; i++) g2 -= i * (d[i] * (d[i] + 1) / 2 + d[i] * fdiv(-ell - i - 1, 5));
    }
    int g1 = md5(c1), gg2 = md5(g2);
    long kc[5]; static Quot q;
    abacus(lam, ell, kc, &q);
    long w = q.size[0] + q.size[1] + q.size[2] + q.size[3] + q.size[4];
    if (w != s) { fprintf(stderr, "s != w\n"); exit(2); }
    int T;
    int M = (n - 24) / 25;
    if (md5(w)) {
        long k1[5]; gamma_map(kc, k1);
        static Elt e; e.maxs = q.maxs;
        memcpy(e.mult, q.mult, sizeof(int) * 5 * (q.maxs + 1));
        elt_canon(&e);
        T = t125(k1, &e);
        if (g_dbg) {
            long b = 0; for (int i = 0; i < 5; i++) b += i * q.size[i];
            g_sigma_tot++;
            if (g1 != md5(3 * gks_crank(kc) + 3)) g_sigma_bad1++;
            if (gg2 != md5(b)) g_sigma_bad2++;
        }
    } else {
        long k1[5], k2[5]; gamma_map(kc, k1); gamma_map(k1, k2);
        T = tB(k2, &q, M);

    }
    if (g_dbg) g_hist[g1][gg2][g_piece][T]++;
    return (unsigned char)(25 * g1 + 5 * gg2 + T);
}

static int g_lam[MAXN + 1];
static int g_n;
static FILE *g_out;
static unsigned char g_buf[1 << 20];
static int g_bl = 0;

static void emit(int ell) {
    g_buf[g_bl++] = crank125(g_lam, ell, g_n);
    if (g_bl == (int)sizeof(g_buf)) { fwrite(g_buf, 1, g_bl, g_out); g_bl = 0; }
}

static void rec(int rem, int maxp, int ell) {
    if (rem == 0) { emit(ell); return; }
    for (int a = rem < maxp ? rem : maxp; a >= 1; a--) { g_lam[ell] = a; rec(rem - a, a, ell + 1); }
}

static void write_stats(const char *out) {
        char nm[1024]; snprintf(nm, sizeof nm, "%s.stats", out);
        FILE *f = fopen(nm, "w");
        fprintf(f, "SIGMA %ld %ld %ld\n", g_sigma_tot, g_sigma_bad1, g_sigma_bad2);
        for (int a = 0; a < 5; a++) for (int b = 0; b < 5; b++) for (int pc = 0; pc < 4; pc++) {
            fprintf(f, "H %d %d %d", a, b, pc);
            for (int t = 0; t < 5; t++) fprintf(f, " %ld", g_hist[a][b][pc][t]);
            fprintf(f, "\n");
        }
        fclose(f);
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage\n"); return 1; }
    if ((!strcmp(argv[1], "enum") || !strcmp(argv[1], "stats")) && argc == 6) {
        g_n = atoi(argv[2]);
        int hi = atoi(argv[3]), lo = atoi(argv[4]);
        g_out = fopen(argv[5], "wb");
        if (!strcmp(argv[1], "stats")) g_dbg = 1;
        for (int a = hi; a >= lo; a--) { g_lam[0] = a; rec(g_n - a, a, 1); }
        fwrite(g_buf, 1, g_bl, g_out); fclose(g_out);
        if (g_dbg) write_stats(argv[5]);
        return 0;
    }
    if ((!strcmp(argv[1], "file") || !strcmp(argv[1], "filestats")) && argc == 5) {
        g_n = atoi(argv[2]);
        if (!strcmp(argv[1], "filestats")) g_dbg = 1;
        FILE *fi = fopen(argv[3], "r");
        g_out = fopen(argv[4], "wb");
        if (!fi || !g_out) { fprintf(stderr, "cannot open\n"); return 1; }
        char line[8192];
        while (fgets(line, sizeof line, fi)) {
            int ell = 0, sum = 0; char *p = line, *e;
            while (1) {
                long v = strtol(p, &e, 10);
                if (e == p) break;
                g_lam[ell++] = (int)v; sum += (int)v; p = e;
            }
            if (ell == 0 && line[0] == '\n') { }
            if (sum != g_n) { fprintf(stderr, "line sums to %d != %d\n", sum, g_n); return 1; }
            for (int j = 1; j < ell; j++) if (g_lam[j] > g_lam[j - 1]) { fprintf(stderr, "not non-increasing\n"); return 1; }
            emit(ell);
        }
        fwrite(g_buf, 1, g_bl, g_out); fclose(g_out); fclose(fi);
        if (g_dbg) write_stats(argv[4]);
        return 0;
    }
    fprintf(stderr, "usage\n");
    return 1;
}
