/* Independent verifier: equidistribution mod 5 of additive-automaton statistics on E_n.
 * Reduction: gauge on a BFS spanning tree (a = 0 on tree edges, f free), exact histogram of
 * (end state, counts mod 5 on the s+1 non-tree edges) over W_n and over ordered words,
 * exact character transform in Z[x]/(x^5-1) with __int128.
 *
 * usage:
 *   fast canon s n            all canonical (BFS-numbered) initially connected tables with s states
 *   fast random s n K seed    K random labeled tables with all states reachable
 *   fast table s n d01 d02 d11 d12 ...       one table (may have unreachable states)
 *   fast dist s n d.. -- a01 a02 a11 a12 .. -- f0 f1 ..   print distribution of stat on E_n for full (a,f)
 * output per table: table, c = #(a_nt, f with f(0)=0) equidistributed, N = full count of (a,f).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

typedef __int128 i128;
#define MAXS 6
#define MAXN 130

static int S, NN;
static int dl[MAXS][2];          /* delta on reachable relabeled automaton */
static int eidx[MAXS][2];        /* -1 tree edge, else digit index */
static int E, V;                 /* number of non-tree edges, 5^E */
static int pw5[16];

static int addv(int v, int e, int k) { /* v + k*unit_e */
    int d = (v / pw5[e]) % 5;
    int nd = (d + k) % 5;
    return v + (nd - d) * pw5[e];
}
static int addvec(int v, const int *dig) {
    int r = 0;
    for (int e = 0; e < E; e++) r += (((v / pw5[e]) % 5 + dig[e]) % 5) * pw5[e];
    return r;
}

/* build BFS tree on reachable part. full table tab[s][2]; returns reachable count, fills relabel map */
static int setup(int s, int tab[][2], int *lab) {
    int order[MAXS], seen[MAXS], head = 0, tail = 0;
    for (int i = 0; i < s; i++) { seen[i] = 0; lab[i] = -1; }
    order[tail++] = 0; seen[0] = 1; lab[0] = 0;
    int par[MAXS][2];
    while (head < tail) {
        int q = order[head++];
        for (int x = 0; x < 2; x++) {
            int t = tab[q][x];
            if (!seen[t]) { seen[t] = 1; lab[t] = tail; par[tail][0] = lab[q]; par[tail][1] = x; order[tail++] = t; }
        }
    }
    S = tail;
    for (int i = 0; i < S; i++) for (int x = 0; x < 2; x++) { dl[i][x] = lab[tab[order[i]][x]]; eidx[i][x] = -2; }
    for (int i = 1; i < S; i++) eidx[par[i][0]][par[i][1]] = -1;
    E = 0;
    for (int i = 0; i < S; i++) for (int x = 0; x < 2; x++) if (eidx[i][x] == -2) eidx[i][x] = E++;
    V = pw5[E];
    return S;
}

static i128 *HW;      /* [r%3][q][v] */
static int64_t *VO;   /* [r][q][v] */
static i128 *T;       /* [q][a][5] */
static int *mp;

static void histograms(void) {
    /* W_n */
    size_t lay = (size_t)S * V;
    memset(HW, 0, sizeof(i128) * 3 * lay);
    HW[0] = 1; /* r=0, q=0, v=0 */
    for (int r = 1; r <= NN; r++) {
        i128 *cur = HW + (size_t)(r % 3) * lay;
        memset(cur, 0, sizeof(i128) * lay);
        for (int x = 0; x < 2; x++) {
            int rr = r - 1 - x;
            if (rr < 0) continue;
            i128 *src = HW + (size_t)(rr % 3) * lay;
            for (int p = 0; p < S; p++) {
                int q = dl[p][x], e = eidx[p][x];
                i128 *sp = src + (size_t)p * V, *dp = cur + (size_t)q * V;
                if (e < 0) for (int v = 0; v < V; v++) dp[v] += sp[v];
                else for (int v = 0; v < V; v++) dp[addv(v, e, 1)] += sp[v];
            }
        }
    }
    /* ordered words: 1^a then parts m>=2 (block 2 1^{m-2}) in nondecreasing order */
    memset(VO, 0, sizeof(int64_t) * (size_t)(NN + 1) * lay);
    {
        int q = 0, dig[16] = {0};
        for (int a = 0; a <= NN; a++) {
            int v = 0; for (int e = 0; e < E; e++) v += (dig[e] % 5) * pw5[e];
            VO[(size_t)a * lay + (size_t)q * V + v] += 1;
            int e = eidx[q][0]; if (e >= 0) dig[e]++;
            q = dl[q][0];
        }
    }
    for (int m = 2; m <= NN; m++) {
        int tgt[MAXS];
        for (int q = 0; q < S; q++) {
            int dig[16] = {0}, t = q, e;
            e = eidx[t][1]; if (e >= 0) dig[e]++; t = dl[t][1];
            for (int i = 0; i < m - 2; i++) { e = eidx[t][0]; if (e >= 0) dig[e]++; t = dl[t][0]; }
            for (int i = 0; i < E; i++) dig[i] %= 5;
            tgt[q] = t;
            for (int v = 0; v < V; v++) mp[(size_t)q * V + v] = addvec(v, dig);
        }
        /* r ascending outer, states inner: V[r] is complete before it is propagated (unbounded knapsack) */
        for (int r = 0; r + m <= NN; r++) {
            for (int q = 0; q < S; q++) {
                int64_t *sp = VO + (size_t)r * lay + (size_t)q * V;
                int64_t *dp = VO + (size_t)(r + m) * lay + (size_t)tgt[q] * V;
                int *mq = mp + (size_t)q * V;
                for (int v = 0; v < V; v++) if (sp[v]) dp[mq[v]] += sp[v];
            }
        }
    }
}

/* careful: in-place knapsack across states is fine since parts are processed in a fixed outer order
 * (m), and within m every r is processed in ascending order for all q before... see note below */

static void transform(void) {
    size_t lay = (size_t)S * V;
    i128 *w = HW + (size_t)(NN % 3) * lay;
    int64_t *o = VO + (size_t)NN * lay;
    for (int q = 0; q < S; q++) {
        i128 *X = T + (size_t)q * V * 5;
        for (int v = 0; v < V; v++) {
            X[5 * v] = w[(size_t)q * V + v] - (i128)o[(size_t)q * V + v];
            for (int j = 1; j < 5; j++) X[5 * v + j] = 0;
        }
        for (int e = 0; e < E; e++) {
            int st = pw5[e];
            for (int base = 0; base < V; base++) {
                if ((base / st) % 5) continue;
                i128 y[5][5], z[5][5];
                for (int d = 0; d < 5; d++) for (int j = 0; j < 5; j++) y[d][j] = X[5 * (base + d * st) + j];
                for (int k = 0; k < 5; k++) {
                    for (int j = 0; j < 5; j++) z[k][j] = 0;
                    for (int d = 0; d < 5; d++) {
                        int r = (k * d) % 5;
                        for (int j = 0; j < 5; j++) z[k][(j + r) % 5] += y[d][j];
                    }
                }
                for (int k = 0; k < 5; k++) for (int j = 0; j < 5; j++) X[5 * (base + k * st) + j] = z[k][j];
            }
        }
    }
}

static long long count_equi(int report, int *hit_a, int *hit_f) {
    long long c = 0;
    int nf = 1; for (int q = 1; q < S; q++) nf *= 5;
    for (int a = 0; a < V; a++) {
        for (int fi = 0; fi < nf; fi++) {
            i128 D[5];
            for (int j = 0; j < 5; j++) D[j] = T[(size_t)a * 5 + j];
            int ff = fi;
            for (int q = 1; q < S; q++) {
                int f = ff % 5; ff /= 5;
                i128 *Y = T + ((size_t)q * V + a) * 5;
                for (int j = 0; j < 5; j++) D[(j + f) % 5] += Y[j];
            }
            if (D[0] == D[1] && D[1] == D[2] && D[2] == D[3] && D[3] == D[4]) {
                if (report && c < 5) { hit_a[c] = a; hit_f[c] = fi; }
                c++;
            }
        }
    }
    return c;
}

static void pr128(i128 x) {
    char b[64]; int i = 63; b[i] = 0; int neg = x < 0; if (neg) x = -x;
    if (x == 0) b[--i] = '0';
    while (x > 0) { b[--i] = '0' + (int)(x % 10); x /= 10; }
    if (neg) b[--i] = '-';
    printf("%s", b + i);
}

static void alloc(void) {
    int s = MAXS - 1; int Vm = pw5[s + 1];
    HW = malloc(sizeof(i128) * 3 * (size_t)s * Vm);
    VO = malloc(sizeof(int64_t) * (size_t)(NN + 1) * s * Vm);
    T = malloc(sizeof(i128) * 5 * (size_t)s * Vm);
    mp = malloc(sizeof(int) * (size_t)s * Vm);
}

static long long ipow5(int k) { long long r = 1; while (k--) r *= 5; return r; }

static void run_table(int s, int tab[][2]) {
    int lab[MAXS];
    setup(s, tab, lab);
    histograms();
    transform();
    int ha[5], hf[5];
    long long c = count_equi(1, ha, hf);
    /* full count: c * 5 (f(0)) * 5^(S-1) (gauge) * 5^(3*(s-S)) (unreachable states free) */
    long long N = c * 5 * ipow5(S - 1) * ipow5(3 * (s - S));
    printf("T");
    for (int q = 0; q < s; q++) printf(" %d%d", tab[q][0], tab[q][1]);
    printf(" reach=%d c=%lld N=%lld", S, c, N);
    for (int i = 0; i < c && i < 5; i++) printf(" hit(a=%d,f=%d)", ha[i], hf[i]);
    printf("\n");
    fflush(stdout);
}

static int all_reach(int s, int tab[][2]) {
    int seen = 1, ch = 1;
    while (ch) { ch = 0; for (int q = 0; q < s; q++) if (seen >> q & 1) for (int x = 0; x < 2; x++) if (!(seen >> tab[q][x] & 1)) { seen |= 1 << tab[q][x]; ch = 1; } }
    return seen == (1 << s) - 1;
}
static int canonical(int s, int tab[][2]) { /* BFS discovery order (letters 1 then 2) is 0,1,..,s-1 */
    int order[MAXS], seen = 1, head = 0, tail = 1; order[0] = 0;
    while (head < tail) { int q = order[head++]; for (int x = 0; x < 2; x++) { int t = tab[q][x]; if (!(seen >> t & 1)) { if (t != tail) return 0; seen |= 1 << t; order[tail++] = t; } } }
    return tail == s;
}

static uint64_t rng;
static uint64_t nxt(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

int main(int argc, char **argv) {
    pw5[0] = 1; for (int i = 1; i < 16; i++) pw5[i] = pw5[i - 1] * 5;
    const char *mode = argv[1];
    int s = atoi(argv[2]); NN = atoi(argv[3]);
    alloc();
    int tab[MAXS][2];
    clock_t t0 = clock();
    if (!strcmp(mode, "canon")) {
        long total = 1; for (int i = 0; i < 2 * s; i++) total *= s;
        long ntab = 0, nreach = 0; long long sumc = 0;
        for (long code = 0; code < total; code++) {
            long c = code;
            for (int q = 0; q < s; q++) for (int x = 0; x < 2; x++) { tab[q][x] = c % s; c /= s; }
            if (!all_reach(s, tab)) continue;
            nreach++;
            if (!canonical(s, tab)) continue;
            ntab++;
            run_table(s, tab);
            int lab[MAXS]; (void)lab;
        }
        printf("SUMMARY canon s=%d n=%d reachable_labeled=%ld canonical=%ld time=%.1fs\n", s, NN, nreach, ntab, (double)(clock() - t0) / CLOCKS_PER_SEC);
    } else if (!strcmp(mode, "random")) {
        int K = atoi(argv[4]); rng = strtoull(argv[5], 0, 10); if (!rng) rng = 88172645463325252ULL;
        for (int k = 0; k < K;) {
            for (int q = 0; q < s; q++) for (int x = 0; x < 2; x++) tab[q][x] = nxt() % s;
            if (!all_reach(s, tab)) continue;
            run_table(s, tab); k++;
        }
        printf("SUMMARY random s=%d n=%d K=%d seed=%s time=%.1fs\n", s, NN, K, argv[5], (double)(clock() - t0) / CLOCKS_PER_SEC);
    } else if (!strcmp(mode, "table")) {
        for (int q = 0; q < s; q++) for (int x = 0; x < 2; x++) tab[q][x] = atoi(argv[4 + 2 * q + x]);
        run_table(s, tab);
    } else if (!strcmp(mode, "dist")) {
        int A[MAXS][2], Fv[MAXS], k = 4, lab[MAXS];
        for (int q = 0; q < s; q++) for (int x = 0; x < 2; x++) tab[q][x] = atoi(argv[k++]);
        for (int q = 0; q < s; q++) for (int x = 0; x < 2; x++) A[q][x] = atoi(argv[k++]);
        for (int q = 0; q < s; q++) Fv[q] = atoi(argv[k++]);
        setup(s, tab, lab);
        histograms(); transform();
        /* gauge: g(0)=0, along BFS tree make a=0 on tree edges; work in relabeled states */
        int a2[MAXS][2], f2[MAXS], g[MAXS], inv[MAXS];
        for (int q = 0; q < s; q++) if (lab[q] >= 0) inv[lab[q]] = q;
        for (int i = 0; i < S; i++) { for (int x = 0; x < 2; x++) a2[i][x] = A[inv[i]][x]; f2[i] = Fv[inv[i]]; }
        g[0] = 0; int done[MAXS] = {1};
        for (int it = 0; it < S; it++) for (int i = 0; i < S; i++) if (done[i]) for (int x = 0; x < 2; x++) if (eidx[i][x] == -1) { int t = dl[i][x]; g[t] = ((g[i] - a2[i][x]) % 5 + 5) % 5; done[t] = 1; }
        int av = 0;
        for (int i = 0; i < S; i++) for (int x = 0; x < 2; x++) if (eidx[i][x] >= 0) av += (((a2[i][x] + g[dl[i][x]] - g[i]) % 5 + 5) % 5) * pw5[eidx[i][x]];
        i128 D[5] = {0, 0, 0, 0, 0};
        for (int q = 0; q < S; q++) { int f = ((f2[q] - g[q]) % 5 + 5) % 5; i128 *Y = T + ((size_t)q * V + av) * 5; for (int j = 0; j < 5; j++) D[(j + f) % 5] += Y[j]; }
        printf("DIST"); for (int j = 0; j < 5; j++) { printf(" "); pr128(D[j]); } printf("\n");
    }
    return 0;
}
