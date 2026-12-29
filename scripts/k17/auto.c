/* Row 4 of STATO-125: additive automata on {1,2} with s states, level 5, on E_n.
 *
 * Statistic: stat(w) = sum of a(q,x) along the path from state 0 + f(end state)  (mod 5).
 * E_n = W_n minus the ordered words 1^{a0} (2 1^{t1}) ... (2 1^{tk}), t1 <= ... <= tk.
 * Equidistribution mod 5  <=>  sum_{E_n} zeta^stat = 0 in Z[zeta_5]; tested in F_P with g of order 5
 * (a nonzero value proves non-equidistribution; a zero is only a candidate, rechecked with the second prime).
 *
 * Reductions (proved in ramo-F/note.md, Giro 125 §4):
 *  - tables: initially connected DFAs in scan-order canonical form (one per class under relabelling 1..s-1);
 *  - coboundary: weights on the s-1 discovering (tree) edges set to 0, absorbed in f;
 *  - shift: adding t*x to every x-edge shifts stat by t*n (constant): cycle weights c modulo t*v;
 *  - Galois: (c,f) and (j c, j f) have conjugate sums: c up to a nonzero scalar;
 *  - f(0) = 0 (constant shift).
 * Modes:
 *   auto search n s part parts            -> search, one line per table with candidates, totals at the end
 *   auto eval n s d0..d(2s-1) a0..a(2s-1) f0..f(s-1)   -> value of the E_n sum mod P1 (for brute-force checks)
 *   auto check n s                         -> for every table and every raw (a,f): direct zero test vs reduced search
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef uint64_t u64;
static u64 P, G5[5];
static const u64 PR[2] = {2147482921ULL, 2147482951ULL};
static const u64 GR[2] = {870035514ULL, 1025815503ULL};
#define P1C 2147482921ULL
static u64 G1_0, G1_1, G1_2, G1_3, G1_4;
static void setprime(int i) { P = PR[i]; G5[0] = 1; for (int k = 1; k < 5; k++) G5[k] = G5[k-1] * GR[i] % P; }

#define MAXS 6
#define MAXN 400
static int N, S;
static int dl[2*MAXS];               /* dl[2q+x-1] */


/* right-to-left reading (REV): the automaton reads the reversed word; W_n is closed under reversal, an ordered word
   reversed is (1^{t_k} 2) ... (1^{t_1} 2) 1^{a}, t_k >= ... >= t_1 >= 0.  Per end state sums over those, modulus Pm. */
static int REV, USE_PRE;
static void ord_rev(const int *a, u64 *Oend, u64 Pm, const u64 *G) {
    static u64 O[MAXN+3][MAXS];
    memset(O, 0, sizeof(u64) * (N+3) * MAXS);
    O[0][0] = 1;
    static int e[MAXN+1][MAXS], w[MAXN+1][MAXS], p1[MAXN+1][MAXS], w1[MAXN+1][MAXS];
    for (int q = 0; q < S; q++) { p1[0][q] = q; w1[0][q] = 0; }
    for (int k = 1; k <= N; k++) for (int q = 0; q < S; q++) {
        int r = p1[k-1][q]; p1[k][q] = dl[2*r]; w1[k][q] = (w1[k-1][q] + a[2*r]) % 5; }
    for (int t = 0; t <= N; t++) for (int q = 0; q < S; q++) {
        int r = p1[t][q]; e[t][q] = dl[2*r+1]; w[t][q] = (w1[t][q] + a[2*r+1]) % 5; }
    for (int t = N - 2; t >= 0; t--) {
        int L = t + 2;
        for (int m = 0; m + L <= N; m++)
            for (int q = 0; q < S; q++) {
                u64 v = O[m][q]; if (!v) continue;
                O[m+L][e[t][q]] = (O[m+L][e[t][q]] + v * G[w[t][q]]) % Pm;
            }
    }
    for (int q = 0; q < S; q++) Oend[q] = 0;
    for (int m = 0; m <= N; m++) for (int q = 0; q < S; q++) {
        u64 v = O[m][q]; if (!v) continue;
        int k = N - m; int r = p1[k][q];
        Oend[r] = (Oend[r] + v * G[w1[k][q]]) % Pm;
    }
}
/* per end state sums over E_N, weights a[2s] mod 5, f = 0 */
static void sums(const int *a, u64 *D) {
    static u64 T[MAXN+3][MAXS], O[MAXN+3][MAXS];
    memset(T, 0, sizeof(u64) * (N+3) * MAXS);
    memset(O, 0, sizeof(u64) * (N+3) * MAXS);
    T[0][0] = 1;
    for (int m = 0; m < N; m++)
        for (int q = 0; q < S; q++) {
            u64 v = T[m][q]; if (!v) continue;
            int r1 = dl[2*q], r2 = dl[2*q+1];
            T[m+1][r1] = (T[m+1][r1] + v * G5[a[2*q]]) % P;
            if (m + 2 <= N) T[m+2][r2] = (T[m+2][r2] + v * G5[a[2*q+1]]) % P;
        }
    /* ordered words: prefix 1^{a0} */
    { int q = 0, w = 0;
      for (int m = 0; m <= N; m++) { O[m][q] = (O[m][q] + G5[w]) % P; w = (w + a[2*q]) % 5; q = dl[2*q]; } }
    /* blocks 2 1^t, t increasing, any multiplicity */
    int e[MAXS], wt[MAXS];
    for (int q = 0; q < S; q++) { e[q] = dl[2*q+1]; wt[q] = a[2*q+1]; }
    for (int t = 0; t + 2 <= N; t++) {
        int L = t + 2;
        for (int m = 0; m + L <= N; m++)
            for (int q = 0; q < S; q++) {
                u64 v = O[m][q]; if (!v) continue;
                O[m+L][e[q]] = (O[m+L][e[q]] + v * G5[wt[q]]) % P;
            }
        for (int q = 0; q < S; q++) { wt[q] = (wt[q] + a[2*e[q]]) % 5; e[q] = dl[2*e[q]]; }
    }
    if (REV) { u64 Oe[MAXS]; ord_rev(a, Oe, P, G5); for (int q = 0; q < S; q++) O[N][q] = Oe[q]; }
    for (int q = 0; q < S; q++) D[q] = (T[N][q] + P - O[N][q]) % P;
}

/* same as sums(), modulus P1 as a compile-time constant (fast path) */
static void sums_fast(const int *a, u64 *D) {
    const u64 G[5] = {G1_0, G1_1, G1_2, G1_3, G1_4};
    static u64 T[MAXN+3][MAXS], O[MAXN+3][MAXS];
    memset(T, 0, sizeof(u64) * (N+3) * MAXS);
    memset(O, 0, sizeof(u64) * (N+3) * MAXS);
    T[0][0] = 1;
    for (int m = 0; m < N; m++)
        for (int q = 0; q < S; q++) {
            u64 v = T[m][q]; if (!v) continue;
            int r1 = dl[2*q], r2 = dl[2*q+1];
            T[m+1][r1] = (T[m+1][r1] + v * G[a[2*q]]) % P1C;
            if (m + 2 <= N) T[m+2][r2] = (T[m+2][r2] + v * G[a[2*q+1]]) % P1C;
        }
    /* ordered words: prefix 1^{a0} */
    { int q = 0, w = 0;
      for (int m = 0; m <= N; m++) { O[m][q] = (O[m][q] + G[w]) % P1C; w = (w + a[2*q]) % 5; q = dl[2*q]; } }
    /* blocks 2 1^t, t increasing, any multiplicity */
    int e[MAXS], wt[MAXS];
    for (int q = 0; q < S; q++) { e[q] = dl[2*q+1]; wt[q] = a[2*q+1]; }
    for (int t = 0; t + 2 <= N; t++) {
        int L = t + 2;
        for (int m = 0; m + L <= N; m++)
            for (int q = 0; q < S; q++) {
                u64 v = O[m][q]; if (!v) continue;
                O[m+L][e[q]] = (O[m+L][e[q]] + v * G[wt[q]]) % P1C;
            }
        for (int q = 0; q < S; q++) { wt[q] = (wt[q] + a[2*e[q]]) % 5; e[q] = dl[2*e[q]]; }
    }
    if (REV) { u64 Oe[MAXS]; ord_rev(a, Oe, P1C, G); for (int q = 0; q < S; q++) O[N][q] = Oe[q]; }
    for (int q = 0; q < S; q++) D[q] = (T[N][q] + P1C - O[N][q]) % P1C;
}

static u64 value(const int *a, const int *f) {
    u64 D[MAXS]; sums(a, D); u64 s = 0;
    for (int q = 0; q < S; q++) s = (s + D[q] * G5[((f[q] % 5) + 5) % 5]) % P;
    return s;
}

/* table structure */
static int tree[2*MAXS], ntree, cyc[2*MAXS], ncyc, vcyc[2*MAXS], pivot;
static void structure(void) {
    int seen[MAXS] = {0}; seen[0] = 1; ntree = ncyc = 0;
    int h[MAXS] = {0};
    for (int p = 0; p < 2*S; p++) {        /* scan order = discovery order */
        int q = p / 2, x = p % 2 + 1, r = dl[p];
        if (!seen[r]) { seen[r] = 1; tree[p] = 1; h[r] = (h[q] + x) % 5; } else tree[p] = 0;
    }
    for (int p = 0; p < 2*S; p++) if (!tree[p]) {
        int q = p / 2, x = p % 2 + 1, r = dl[p];
        cyc[ncyc] = p; vcyc[ncyc] = ((x + h[q] - h[r]) % 5 + 5) % 5; ncyc++;
    }
    pivot = -1; for (int i = 0; i < ncyc; i++) if (vcyc[i]) { pivot = i; break; }
}

/* normalise raw (a,f) to (c, f') ; returns 0 */
static void normalise(const int *a0, const int *f0, int *c, int *fo) {
    int a[2*MAXS], f[MAXS], h[MAXS];
    memcpy(a, a0, sizeof(int)*2*S); memcpy(f, f0, sizeof(int)*S);
    for (int rep = 0; rep < 2; rep++) {
        /* coboundary to kill tree weights: a' = a + h(r) - h(q), f' = f - h */
        for (int q = 0; q < S; q++) h[q] = 0;
        for (int p = 0; p < 2*S; p++) if (tree[p]) { int q = p/2, r = dl[p]; h[r] = ((h[q] - a[p]) % 5 + 5) % 5; }
        for (int p = 0; p < 2*S; p++) { int q = p/2, r = dl[p]; a[p] = ((a[p] + h[r] - h[q]) % 5 + 10) % 5; }
        for (int q = 0; q < S; q++) f[q] = ((f[q] - h[q]) % 5 + 5) % 5;
        if (rep == 0 && pivot >= 0) {
            int ci = a[cyc[pivot]], vi = vcyc[pivot], inv[5] = {0,1,3,2,4};
            int t = ci * inv[vi] % 5;
            for (int p = 0; p < 2*S; p++) a[p] = ((a[p] - t * (p % 2 + 1)) % 5 + 10) % 5;
        } else break;
    }
    for (int i = 0; i < ncyc; i++) c[i] = a[cyc[i]];
    int f00 = f[0]; for (int q = 0; q < S; q++) f[q] = (f[q] - f00 + 5) % 5;
    int j = 0; for (int i = 0; i < ncyc; i++) if (c[i]) { j = c[i]; break; }
    if (!j) for (int q = 0; q < S; q++) if (f[q]) { j = f[q]; break; }
    if (j) { int inv[5] = {0,1,3,2,4}; int u = inv[j];
        for (int i = 0; i < ncyc; i++) c[i] = c[i] * u % 5; for (int q = 0; q < S; q++) f[q] = f[q] * u % 5; }
    memcpy(fo, f, sizeof(int)*S);
}

/* enumerate representatives c: c[pivot] = 0, first nonzero = 1 (or c = 0) */
static int next_c(int *c) {
    for (;;) {
        int i = ncyc - 1;
        while (i >= 0) { c[i]++; if (c[i] < 5) break; c[i] = 0; i--; }
        if (i < 0) return 0;
        if (pivot >= 0 && c[pivot]) continue;
        int j = 0; for (int k = 0; k < ncyc; k++) if (c[k]) { j = c[k]; break; }
        if (j == 1) return 1;
    }
}

typedef struct { int c[2*MAXS]; int f[MAXS]; } sol_t;
static sol_t sols[100000]; static int nsols;
static long long ncand1;

/* batched fast path: NB weight vectors at once (independent chains for the modular multiplier) */
#define NB 8
static void sums_batch(int nb, int A[NB][2*MAXS], u64 D[NB][MAXS]) {
    static u64 T[MAXN+3][MAXS][NB], O[MAXN+3][MAXS][NB];
    const u64 G[5] = {G1_0, G1_1, G1_2, G1_3, G1_4};
    memset(T, 0, sizeof(u64) * (N+3) * MAXS * NB);
    memset(O, 0, sizeof(u64) * (N+3) * MAXS * NB);
    for (int b = 0; b < NB; b++) T[0][0][b] = 1;
    u64 g1[MAXS][NB], g2[MAXS][NB];
    for (int q = 0; q < S; q++) for (int b = 0; b < NB; b++) { g1[q][b] = G[A[b][2*q]]; g2[q][b] = G[A[b][2*q+1]]; }
    for (int m = 0; m < N; m++)
        for (int q = 0; q < S; q++) {
            int r1 = dl[2*q], r2 = dl[2*q+1];
            for (int b = 0; b < NB; b++) T[m+1][r1][b] = (T[m+1][r1][b] + T[m][q][b] * g1[q][b]) % P1C;
            if (m + 2 <= N) for (int b = 0; b < NB; b++) T[m+2][r2][b] = (T[m+2][r2][b] + T[m][q][b] * g2[q][b]) % P1C;
        }
    for (int b = 0; b < NB; b++) { int q = 0, w = 0;
        for (int m = 0; m <= N; m++) { O[m][q][b] = (O[m][q][b] + G[w]) % P1C; w = (w + A[b][2*q]) % 5; q = dl[2*q]; } }
    int e[MAXS]; int wt[MAXS][NB]; u64 gw[MAXS][NB];
    for (int q = 0; q < S; q++) { e[q] = dl[2*q+1]; for (int b = 0; b < NB; b++) wt[q][b] = A[b][2*q+1]; }
    for (int t = 0; t + 2 <= N; t++) {
        int L = t + 2;
        for (int q = 0; q < S; q++) for (int b = 0; b < NB; b++) gw[q][b] = G[wt[q][b]];
        for (int m = 0; m + L <= N; m++)
            for (int q = 0; q < S; q++) {
                u64 *src = O[m][q], *dst = O[m+L][e[q]], *gg = gw[q];
                for (int b = 0; b < NB; b++) dst[b] = (dst[b] + src[b] * gg[b]) % P1C;
            }
        for (int q = 0; q < S; q++) { for (int b = 0; b < NB; b++) wt[q][b] = (wt[q][b] + A[b][2*e[q]]) % 5; e[q] = dl[2*e[q]]; }
    }
    if (REV) for (int b = 0; b < nb; b++) { u64 Oe[MAXS]; ord_rev(A[b], Oe, P1C, G); for (int q = 0; q < S; q++) O[N][q][b] = Oe[q]; }
    for (int b = 0; b < nb; b++) for (int q = 0; q < S; q++) D[b][q] = (T[N][q][b] + P1C - O[N][q][b]) % P1C;
}


/* candidates: all f with f(0)=0 and sum zero mod P1, rechecked with P2 */
static void fsearch(const int *c, const int *a, const u64 *D) {
    u64 Dg[MAXS][5];
    for (int q = 0; q < S; q++) for (int k = 0; k < 5; k++) Dg[q][k] = D[q] * G5[k] % P1C;
    for (int q = S; q < MAXS; q++) for (int k = 0; k < 5; k++) Dg[q][k] = (k == 0) ? 0 : P1C; /* padding: only k=0 */
    int hits[4096][MAXS]; int nh = 0;
    int lim[MAXS]; for (int q = 0; q < MAXS; q++) lim[q] = (q < S) ? 5 : 1;
    for (int i1 = 0; i1 < lim[1]; i1++) { u64 s1 = D[0] + Dg[1][i1];
    for (int i2 = 0; i2 < lim[2]; i2++) { u64 s2 = s1 + Dg[2][i2];
    for (int i3 = 0; i3 < lim[3]; i3++) { u64 s3 = s2 + Dg[3][i3];
    for (int i4 = 0; i4 < lim[4]; i4++) { u64 s4 = s3 + Dg[4][i4];
    for (int i5 = 0; i5 < lim[5]; i5++) { u64 s5 = s4 + Dg[5][i5];
        if (s5 % P1C == 0 && nh < 4096) { int *h = hits[nh++]; h[0] = 0; h[1] = i1; h[2] = i2; h[3] = i3; h[4] = i4; h[5] = i5; }
    }}}}}
    if (!nh) return;
    ncand1 += nh;
    setprime(1);
    u64 D2[MAXS]; sums(a, D2);
    for (int i = 0; i < nh; i++) {
        u64 s = 0;
        for (int q = 0; q < S; q++) s = (s + D2[q] * G5[hits[i][q]]) % P;
        if (s == 0 && nsols < 100000) {
            memcpy(sols[nsols].c, c, sizeof(int)*ncyc); memcpy(sols[nsols].f, hits[i], sizeof(int)*S); nsols++;
        }
    }
    setprime(0);
}

static int bufc[NB][2*MAXS], bufa[NB][2*MAXS], nbuf;
static void flush(void) {
    if (!nbuf) return;
    for (int b = nbuf; b < NB; b++) memcpy(bufa[b], bufa[0], sizeof(bufa[0]));
    u64 D[NB][MAXS]; sums_batch(nbuf, bufa, D);
    for (int b = 0; b < nbuf; b++) fsearch(bufc[b], bufa[b], D[b]);
    nbuf = 0;
}
/* Prefilter (proved): the ordered words are p(N) of the words, so |sigma(S_ord)| <= p(N) in every complex embedding.
   If |sigma_1(S_W)| > p(N) for an f, the E_N sum is nonzero for that f.  S_W is computed in double; the rounding
   error of each entry is bounded by EPSB * (number of words reaching it), EPSB = 1e-12 >> 500 * 2^-53 (a path has
   at most 2N + 2 roundings of products of unit complex numbers and sums); the f combination adds 1e-14 * sum|t_q|. */
#include <math.h>
static double pN, cntN[MAXS]; static long long npre, nexact;
static void counts(void) {
    static double C[MAXN+3][MAXS];
    memset(C, 0, sizeof(C)); C[0][0] = 1;
    for (int m = 0; m < N; m++) for (int q = 0; q < S; q++) {
        C[m+1][dl[2*q]] += C[m][q]; if (m + 2 <= N) C[m+2][dl[2*q+1]] += C[m][q]; }
    for (int q = 0; q < S; q++) cntN[q] = C[N][q];
}
#define EPSB 5e-13
/* W_N sums per end state in the embedding zeta -> exp(2 pi i jj / 5); returns the threshold for |V| */
static double wsum_emb(const int *a, int jj, double tr[MAXS][5], double ti[MAXS][5]) {
    static double Tr[MAXN+3][MAXS], Ti[MAXN+3][MAXS];
    double zr[5], zi[5];
    for (int k = 0; k < 5; k++) { zr[k] = cos(2*M_PI*((jj*k)%5)/5); zi[k] = sin(2*M_PI*((jj*k)%5)/5); }
    memset(Tr, 0, sizeof(double)*(N+3)*MAXS); memset(Ti, 0, sizeof(double)*(N+3)*MAXS);
    Tr[0][0] = 1;
    for (int m = 0; m < N; m++) for (int q = 0; q < S; q++) {
        double vr = Tr[m][q], vi = Ti[m][q];
        int r1 = dl[2*q], r2 = dl[2*q+1], k1 = a[2*q], k2 = a[2*q+1];
        Tr[m+1][r1] += vr*zr[k1] - vi*zi[k1]; Ti[m+1][r1] += vr*zi[k1] + vi*zr[k1];
        if (m + 2 <= N) { Tr[m+2][r2] += vr*zr[k2] - vi*zi[k2]; Ti[m+2][r2] += vr*zi[k2] + vi*zr[k2]; }
    }
    double err = 0, sabs = 0;
    for (int q = 0; q < S; q++) { err += EPSB * cntN[q]; sabs += hypot(Tr[N][q], Ti[N][q]); }
    for (int q = 0; q < MAXS; q++) for (int k = 0; k < 5; k++) {
        if (q < S) { tr[q][k] = Tr[N][q]*zr[k] - Ti[N][q]*zi[k]; ti[q][k] = Tr[N][q]*zi[k] + Ti[N][q]*zr[k]; }
        else { tr[q][k] = 0; ti[q][k] = 0; } }
    return pN + err + 1e-14 * sabs;
}
/* 1 if, for every f with f(0) = 0, |sigma_1(S_W)| or |sigma_2(S_W)| exceeds the bound: then S_W != S_ord for every f
   (sigma_3, sigma_4 are the complex conjugates of sigma_2, sigma_1). Note sigma_j maps zeta^{f} to exp(2 pi i j f/5),
   and the tables tr/ti below already contain that factor for each k = f(q). */
static int prefilter_rejects(const int *a) {
    double ar[MAXS][5], ai[MAXS][5], br[MAXS][5], bi[MAXS][5];
    double t1 = wsum_emb(a, 1, ar, ai), t2 = wsum_emb(a, 2, br, bi);
    double h1 = t1 * t1, h2 = t2 * t2;
    int lim[MAXS]; for (int q = 0; q < MAXS; q++) lim[q] = (q < S) ? 5 : 1;
    for (int i1 = 0; i1 < lim[1]; i1++) {
    for (int i2 = 0; i2 < lim[2]; i2++) {
    for (int i3 = 0; i3 < lim[3]; i3++) {
    for (int i4 = 0; i4 < lim[4]; i4++) { double r4 = ar[0][0]+ar[1][i1]+ar[2][i2]+ar[3][i3]+ar[4][i4], j4 = ai[0][0]+ai[1][i1]+ai[2][i2]+ai[3][i3]+ai[4][i4];
    for (int i5 = 0; i5 < lim[5]; i5++) { double r5 = r4 + ar[5][i5], j5 = j4 + ai[5][i5];
        if (r5*r5 + j5*j5 > h1) continue;
        double s5 = br[0][0]+br[1][i1]+br[2][i2]+br[3][i3]+br[4][i4]+br[5][i5], u5 = bi[0][0]+bi[1][i1]+bi[2][i2]+bi[3][i3]+bi[4][i4]+bi[5][i5];
        if (s5*s5 + u5*u5 <= h2) return 0;
    }}}}}
    return 1;
}
static void search_c(const int *c) {
    int *a = bufa[nbuf]; memset(a, 0, sizeof(int)*2*MAXS);
    for (int i = 0; i < ncyc; i++) a[cyc[i]] = c[i];
    if (USE_PRE && prefilter_rejects(a)) { npre++; return; }
    nexact++;
    memcpy(bufc[nbuf], c, sizeof(int)*2*MAXS); nbuf++;
    if (nbuf == NB) flush();
}

static void search_table(void) {
    structure(); nsols = 0; nbuf = 0; if (USE_PRE) counts();
    int c[2*MAXS] = {0};
    search_c(c);
    while (next_c(c)) search_c(c);
    flush();
}

/* table enumeration in scan-order canonical form */
static long long ntab; static int part, parts; static int mode;
static long long totsol; static long long nc_tab;
static void on_table(void);
static void gen(int p, int maxd) {
    if (p == 2*S) { if (maxd == S-1) on_table(); return; }
    int q = p / 2; if (q > maxd) return;
    for (int r = 0; r <= maxd; r++) { dl[p] = r; gen(p+1, maxd); }
    if (maxd + 1 < S) { dl[p] = maxd + 1; gen(p+1, maxd + 1); }
}

static int sol_has(const int *c, const int *f) {
    for (int i = 0; i < nsols; i++)
        if (!memcmp(sols[i].c, c, sizeof(int)*ncyc) && !memcmp(sols[i].f, f, sizeof(int)*S)) return 1;
    return 0;
}

static long long chk_raw, chk_zero, chk_bad;
static void on_table(void) {
    long long id = ntab++;
    if (mode == 2) return;                          /* count only */
    if (id % parts != part) return;
    search_table();
    totsol += nsols;
    if (mode == 0) {
        if (nsols) {
            printf("table %lld dl=", id); for (int p = 0; p < 2*S; p++) printf("%d", dl[p]);
            printf(" solutions(level 5) %d\n", nsols);
            for (int i = 0; i < nsols && i < 20; i++) {
                printf("   c="); for (int k = 0; k < ncyc; k++) printf("%d", sols[i].c[k]);
                printf(" cyc="); for (int k = 0; k < ncyc; k++) printf("%d,", cyc[k]);
                printf(" f="); for (int q = 0; q < S; q++) printf("%d", sols[i].f[q]); printf("\n");
            }
        }
        if (id % 1000 == part) { fprintf(stderr, "[%lld tables, %lld sol, cand %lld]\n", id, totsol, ncand1); }
        fflush(stdout);
    } else if (mode == 1) {
        /* brute force over all raw (a, f) */
        int K = 2*S; long long tot = 1; for (int i = 0; i < K + S; i++) tot *= 5;
        int a[2*MAXS], f[MAXS], c[2*MAXS], fo[MAXS];
        for (long long code = 0; code < tot; code++) {
            long long cc = code;
            for (int i = 0; i < K; i++) { a[i] = cc % 5; cc /= 5; }
            for (int q = 0; q < S; q++) { f[q] = cc % 5; cc /= 5; }
            setprime(0); u64 v = value(a, f);
            int z = 0;
            if (v == 0) { setprime(1); z = (value(a, f) == 0); setprime(0); }
            normalise(a, f, c, fo);
            int in = sol_has(c, fo);
            chk_raw++; chk_zero += z; if (z != in) chk_bad++;
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
    const char *m = argv[1];
    if (getenv("K17_REV")) REV = 1;
    if (getenv("K17_PRE")) USE_PRE = 1;
    N = atoi(argv[2]); S = atoi(argv[3]);
    { /* p(N) by the pentagonal recurrence, in double (exact up to 2^53) */
      static double p[MAXN+1]; p[0] = 1;
      for (int n = 1; n <= MAXN; n++) { double s = 0; for (int k = 1;; k++) { int g1 = k*(3*k-1)/2, g2 = k*(3*k+1)/2; if (g1 > n) break;
        double sg = (k % 2) ? 1 : -1; s += sg * p[n-g1]; if (g2 <= n) s += sg * p[n-g2]; } p[n] = s; }
      pN = p[N] * (1 + 1e-12); }
    if (!strcmp(m, "eval")) {
        int a[2*MAXS], f[MAXS];
        for (int p = 0; p < 2*S; p++) dl[p] = atoi(argv[4+p]);
        for (int p = 0; p < 2*S; p++) a[p] = atoi(argv[4+2*S+p]);
        for (int q = 0; q < S; q++) f[q] = atoi(argv[4+4*S+q]);
        setprime(0); printf("%llu\n", (unsigned long long)value(a, f)); return 0;
    }
    if (!strcmp(m, "search")) { mode = 0; part = atoi(argv[4]); parts = atoi(argv[5]); }
    else if (!strcmp(m, "check")) { mode = 1; part = 0; parts = 1; }
    else if (!strcmp(m, "count")) { mode = 2; part = 0; parts = 1; }
    setprime(0); G1_0 = G5[0]; G1_1 = G5[1]; G1_2 = G5[2]; G1_3 = G5[3]; G1_4 = G5[4];
    gen(0, 0);
    if (mode == 2) printf("tables %lld\n", ntab);
    if (mode == 0) printf("totals%s n=%d s=%d part %d/%d: tables %lld (all parts), solutions(level 5) %lld, F_P candidates %lld, prefilter %lld exact %lld\n",
                          REV ? " rev" : "", N, S, part, parts, ntab, totsol, ncand1, npre, nexact);
    if (mode == 1) printf("check%s n=%d s=%d: raw %lld, zero %lld, mismatches %lld, reduced solutions %lld\n",
                          REV ? " rev" : "", N, S, chk_raw, chk_zero, chk_bad, totsol);
    return 0;
}
