/* Independent enumerator of partitions of n (ZS1) with 15 statistics.
   Modes:
     dump  n                       print S(lambda) per partition
     span  n                       affine span of S mod 5 (echelon basis of differences)
     check n m c u1..u15           count partitions with u.S != c mod m (relation check)
     dist  n m a1..a15             exact counts of a.S mod m
     fft5  n p g d i1..id          H(x)=#{S_p = x}; transform sum H(x) w^{b.x}, w=g^((p-1)/5); list zeros
     fft25 n p g d i1..id r1..r15  K(x)=sum w25^{r.S}; transform with w25^5; list zeros
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define NS 15
static int x[512];

static void stats(int m, int h, long long *S) {
    int w = m - h; /* number of parts equal to 1 */
    int i;
    long long crank;
    if (w == 0) crank = x[1];
    else { int c = 0; for (i = 1; i <= m && x[i] > w; i++) c++; crank = c - w; }
    int durf = 0; for (i = 1; i <= m; i++) if (x[i] >= i) durf = i; else break;
    int dist = 0; for (i = 1; i <= m; i++) if (i == 1 || x[i] != x[i-1]) dist++;
    int bg = 0, odd = 0; long long nlam = 0, sumsq = 0;
    for (i = 1; i <= m; i++) {
        if (x[i] & 1) { odd++; bg += (i & 1) ? 1 : -1; }
        nlam += (long long)(i - 1) * x[i];
        sumsq += (long long)x[i] * x[i];
    }
    int B = m > 0 ? 5 * ((m + 4) / 5) : 5;
    int cnt[5] = {0,0,0,0,0};
    for (i = 1; i <= B; i++) { int b = (i <= m ? x[i] : 0) - i + B; cnt[b % 5]++; }
    /* core via abacus: runner r holds cnt[r] beads at r, r+5, ... */
    static char pos[1024];
    int top = 0;
    for (int r = 0; r < 5; r++) { int t = r + 5 * (cnt[r] - 1); if (t > top) top = t; }
    memset(pos, 0, top + 1);
    for (int r = 0; r < 5; r++) for (int k = 0; k < cnt[r]; k++) pos[r + 5 * k] = 1;
    int lk = 0, idx = 0;
    for (int q = top; q >= 0; q--) if (pos[q]) { idx++; if (q + idx - B > 0) lk++; else break; }
    S[0] = crank; S[1] = m; S[2] = m ? x[1] : 0; S[3] = durf; S[4] = w; S[5] = dist;
    S[6] = bg; S[7] = odd; S[8] = nlam; S[9] = sumsq;
    for (i = 0; i < 4; i++) S[10 + i] = cnt[i] - B / 5;
    S[14] = lk;
}

static inline int md(long long v, int m) { long long r = v % m; return (int)(r < 0 ? r + m : r); }

/* generic enumeration with callback */
typedef void (*cb_t)(const long long *S);
static unsigned long long total = 0;
static void enumerate(int n, cb_t cb) {
    long long S[NS];
    int m, h, i;
    for (i = 1; i <= n; i++) x[i] = 1;
    x[1] = n; m = 1; h = (n > 1) ? 1 : 0;
    if (n == 1) h = 0;
    stats(m, h, S); cb(S); total++;
    if (n == 1) return;
    while (x[1] != 1) {
        if (x[h] == 2) { m++; x[h] = 1; h--; }
        else {
            int r = x[h] - 1, t = m - h + 1;
            x[h] = r;
            while (t >= r) { h++; x[h] = r; t -= r; }
            if (t == 0) m = h;
            else { m = h + 1; if (t > 1) { h++; x[h] = t; } }
        }
        for (i = m + 1; i <= n; i++) x[i] = 1; /* keep tail clean (not read) */
        stats(m, h, S); cb(S); total++;
    }
}

/* ---- dump ---- */
static void cb_dump(const long long *S) {
    for (int k = 0; k < NS; k++) printf(k ? " %lld" : "%lld", S[k]);
    printf("\n");
}

/* ---- span ---- */
static int v0[NS], have0 = 0, rank_ = 0, basis[NS][NS], piv[NS];
static const int inv5[5] = {0, 1, 3, 2, 4};
static void cb_span(const long long *S) {
    int v[NS];
    if (!have0) { for (int k = 0; k < NS; k++) v0[k] = md(S[k], 5); have0 = 1; return; }
    for (int k = 0; k < NS; k++) v[k] = md(S[k] - v0[k], 5);
    for (int j = 0; j < rank_; j++) {
        int c = v[piv[j]];
        if (c) for (int k = 0; k < NS; k++) v[k] = (v[k] - c * basis[j][k] % 5 + 25) % 5;
    }
    int p = -1; for (int k = 0; k < NS; k++) if (v[k]) { p = k; break; }
    if (p < 0) return;
    int iv = inv5[v[p]];
    for (int k = 0; k < NS; k++) v[k] = v[k] * iv % 5;
    for (int j = 0; j < rank_; j++) { int c = basis[j][p]; if (c) for (int k = 0; k < NS; k++) basis[j][k] = (basis[j][k] - c * v[k] % 5 + 25) % 5; }
    memcpy(basis[rank_], v, sizeof v); piv[rank_] = p; rank_++;
}

/* ---- check / dist ---- */
static int gm, gc, ga[NS];
static unsigned long long dcount[1024], bad = 0;
static void cb_check(const long long *S) {
    long long s = 0; for (int k = 0; k < NS; k++) s += (long long)ga[k] * S[k];
    if (md(s, gm) != gc) bad++;
}
static void cb_dist(const long long *S) {
    long long s = 0; for (int k = 0; k < NS; k++) s += (long long)ga[k] * S[k];
    dcount[md(s, gm)]++;
}

/* ---- fft ---- */
static uint64_t P; static int D, idxs[NS]; static uint32_t *H; static uint64_t pw25[25]; static int gr[NS];
static uint64_t powmod(uint64_t b, uint64_t e, uint64_t p) { uint64_t r = 1; b %= p; while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; } return r; }
static inline uint64_t cellidx(const long long *S) { uint64_t c = 0, mul = 1; for (int k = 0; k < D; k++) { c += md(S[idxs[k]], 5) * mul; mul *= 5; } return c; }
static void cb_h5(const long long *S) { H[cellidx(S)] += 1; }
static void cb_h25(const long long *S) {
    long long s = 0; for (int k = 0; k < NS; k++) s += (long long)gr[k] * S[k];
    uint64_t c = cellidx(S); uint64_t v = H[c] + pw25[md(s, 25)]; if (v >= P) v -= P; H[c] = (uint32_t)v;
}
static void fft(uint64_t z /* order-5 root */) {
    uint64_t W[5]; for (int i = 0; i < 5; i++) W[i] = powmod(z, i, P);
    uint64_t N = 1; for (int k = 0; k < D; k++) N *= 5;
    for (int k = 0, s = 1; k < D; k++, s *= 5) {
        uint64_t blk = (uint64_t)s * 5;
        for (uint64_t b0 = 0; b0 < N; b0 += blk)
            for (uint64_t j = 0; j < (uint64_t)s; j++) {
                uint64_t a[5], y[5];
                for (int t = 0; t < 5; t++) a[t] = H[b0 + j + (uint64_t)t * s];
                for (int t = 0; t < 5; t++) {
                    uint64_t acc = a[0];
                    for (int u = 1; u < 5; u++) acc += a[u] * W[(t * u) % 5] % P;
                    y[t] = acc % P;
                }
                for (int t = 0; t < 5; t++) H[b0 + j + (uint64_t)t * s] = (uint32_t)y[t];
            }
    }
}
static void report_zeros(void) {
    uint64_t N = 1; for (int k = 0; k < D; k++) N *= 5;
    uint64_t nz = 0;
    printf("value_at_0 %u\n", H[0]);
    if (getenv("K16_ALL")) for (uint64_t c = 0; c < N; c++) printf("val %llu %u\n", (unsigned long long)c, H[c]);
    for (uint64_t c = 0; c < N; c++) if (H[c] == 0) {
        nz++;
        if (nz <= (getenv("K16_MAXZ") ? strtoull(getenv("K16_MAXZ"),0,10) : 5000)) { printf("zero"); uint64_t t = c; for (int k = 0; k < D; k++) { printf(" %d", (int)(t % 5)); t /= 5; } printf("\n"); }
    }
    printf("nzeros %llu\n", (unsigned long long)nz);
}

/* ---- fft25h: per line l, class i: E(w) = sum_{r.S = i mod 5} w5^{((r.S - i) mod 25)/5} w5^{w.x_I} ---- */
#define MAXL 8
static int NL, hidx[MAXL][NS], hr[MAXL][NS], hcls[MAXL], HD; static uint32_t *HH[MAXL]; static uint64_t pw5[5];
static void cb_h25h(const long long *S) {
    for (int l = 0; l < NL; l++) {
        long long s = 0; for (int k = 0; k < NS; k++) s += (long long)hr[l][k] * S[k];
        if (md(s, 5) != hcls[l]) continue;
        int t = md(s - hcls[l], 25) / 5;
        uint64_t c = 0, mul = 1; for (int k = 0; k < HD; k++) { c += md(S[hidx[l][k]], 5) * mul; mul *= 5; }
        uint64_t v = HH[l][c] + pw5[t]; if (v >= P) v -= P; HH[l][c] = (uint32_t)v;
    }
}

int main(int argc, char **argv) {
    const char *mode = argv[1]; int n = atoi(argv[2]);
    clock_t t0 = clock();
    if (!strcmp(mode, "dump")) enumerate(n, cb_dump);
    else if (!strcmp(mode, "span")) {
        enumerate(n, cb_span);
        printf("v0"); for (int k = 0; k < NS; k++) printf(" %d", v0[k]); printf("\nrank %d\n", rank_);
        for (int j = 0; j < rank_; j++) { printf("b"); for (int k = 0; k < NS; k++) printf(" %d", basis[j][k]); printf("\n"); }
    } else if (!strcmp(mode, "check")) {
        gm = atoi(argv[3]); gc = atoi(argv[4]); for (int k = 0; k < NS; k++) ga[k] = atoi(argv[5 + k]);
        enumerate(n, cb_check); printf("bad %llu\n", bad);
    } else if (!strcmp(mode, "dist")) {
        gm = atoi(argv[3]); for (int k = 0; k < NS; k++) ga[k] = atoi(argv[4 + k]);
        enumerate(n, cb_dist); printf("dist"); for (int j = 0; j < gm; j++) printf(" %llu", dcount[j]); printf("\n");
    } else if (!strcmp(mode, "fft5") || !strcmp(mode, "fft25")) {
        int is25 = !strcmp(mode, "fft25");
        P = strtoull(argv[3], 0, 10); uint64_t g = strtoull(argv[4], 0, 10); D = atoi(argv[5]);
        for (int k = 0; k < D; k++) idxs[k] = atoi(argv[6 + k]);
        if (is25) for (int k = 0; k < NS; k++) gr[k] = atoi(argv[6 + D + k]);
        uint64_t N = 1; for (int k = 0; k < D; k++) N *= 5;
        H = calloc(N, sizeof(uint32_t)); if (!H) { fprintf(stderr, "oom\n"); return 1; }
        uint64_t w25 = powmod(g, (P - 1) / 25, P), w5 = powmod(g, (P - 1) / 5, P);
        for (int i = 0; i < 25; i++) pw25[i] = powmod(w25, i, P);
        if (is25) { if (powmod(w25, 5, P) == 1) { fprintf(stderr, "bad w25\n"); return 1; } enumerate(n, cb_h25); fft(powmod(w25, 5, P)); }
        else { if (w5 == 1) { fprintf(stderr, "bad w5\n"); return 1; } enumerate(n, cb_h5); fft(w5); }
        fprintf(stderr, "enum+fft done\n");
        report_zeros();
    }
    else if (!strcmp(mode, "fft25h")) {
        /* fft25h n P g D NL then NL x (D idx, 15 r, cls) */
        P = strtoull(argv[3], 0, 10); uint64_t g = strtoull(argv[4], 0, 10); HD = atoi(argv[5]); NL = atoi(argv[6]);
        int a = 7;
        for (int l = 0; l < NL; l++) {
            for (int k = 0; k < HD; k++) hidx[l][k] = atoi(argv[a++]);
            for (int k = 0; k < NS; k++) hr[l][k] = atoi(argv[a++]);
            hcls[l] = atoi(argv[a++]);
        }
        uint64_t N = 1; for (int k = 0; k < HD; k++) N *= 5;
        for (int l = 0; l < NL; l++) { HH[l] = calloc(N, sizeof(uint32_t)); if (!HH[l]) { fprintf(stderr, "oom\n"); return 1; } }
        uint64_t w5 = powmod(g, (P - 1) / 5, P); if (w5 == 1) { fprintf(stderr, "bad w5\n"); return 1; }
        for (int i = 0; i < 5; i++) pw5[i] = powmod(w5, i, P);
        enumerate(n, cb_h25h);
        D = HD;
        for (int l = 0; l < NL; l++) {
            H = HH[l]; fft(w5);
            printf("line %d\n", l); report_zeros();
            free(HH[l]);
        }
    }
    fprintf(stderr, "partitions %llu cpu %.1fs\n", total, (double)(clock() - t0) / CLOCKS_PER_SEC);
    return 0;
}
