/* Independent verification written only from DEFINIZIONI.md.
 * Usage: ./verifica N [check]
 *   enumerates all partitions of N, computes Garvan cell (g1,g2) and
 *   x(lambda) = (c1..c4, m0..m4) mod 5, then for every form a != 0 in (Z/5)^9
 *   the exact class sizes globally and per cell (transform in Z[y]/(y^5-1)).
 *   "check": additionally verifies, for every (charge vector, quotient sizes)
 *   pair, that its multiplicity equals prod p(m_r) (abacus bijection). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define NX 1953125 /* 5^9 */
#define MAXN 128

static int N;
static int lam[MAXN + 8];
static uint32_t *cnt; /* [25][NX] */
static uint64_t ncount = 0;
static uint64_t cellsz[25];
static uint64_t g1hist[5];
static int docheck = 0;
static uint64_t *keys = NULL;
static uint64_t nkeys = 0, keycap = 0;
static uint64_t nbadcons = 0;

static inline int mod5(long x) { long r = x % 5; return (int)(r < 0 ? r + 5 : r); }
static inline long fdiv5(long x) { return (x - mod5(x)) / 5; }

static void leaf(int m) {
    long r[5] = {0, 0, 0, 0, 0};
    for (int i = 1; i <= m; i++) {
        int L = lam[i];
        for (int j = 1; j <= L; j++) r[mod5(j - i)]++;
    }
    int g1 = mod5(2 * r[1] - r[2] + r[3] - 2 * r[4]);
    long s = r[0];
    for (int i = 0; i < 5; i++) s -= r[i] * r[i] - r[i] * r[(i + 1) % 5];
    int g2;
    if (mod5(s) == 0) {
        g2 = mod5(r[2] - r[3]);
    } else {
        long d[5] = {0, 0, 0, 0, 0}, D[5];
        long c3 = 0;
        for (int j = 1; j <= m; j++) {
            long x = lam[j] - j;
            d[mod5(x)]++;
            c3 += x * fdiv5(x);
        }
        for (long y = -m - 1; y >= -m - 5; y--) D[mod5(y)] = fdiv5(y);
        for (int i = 1; i <= 4; i++) c3 -= i * (d[i] * (d[i] + 1) / 2 + d[i] * D[i]);
        g2 = mod5(c3);
    }
    int cell = 5 * g1 + g2;

    /* abacus */
    int B = 5 * ((m + 4) / 5);
    if (B == 0) B = 5;
    int k[5] = {0, 0, 0, 0, 0};
    long pos[5][MAXN];
    for (int i = 1; i <= B; i++) {
        long li = (i <= m) ? lam[i] : 0;
        long beta = li + B - i;          /* strictly decreasing in i */
        int w = mod5(beta);
        pos[w][k[w]++] = fdiv5(beta);    /* so positions on each wire come descending */
    }
    long c[5], mq[5], csum = 0, msum = 0;
    for (int w = 0; w < 5; w++) {
        c[w] = k[w] - B / 5;
        csum += c[w];
        long t = 0;
        for (int j = 1; j <= k[w]; j++) t += pos[w][j - 1] - (k[w] - j);
        mq[w] = t;
        msum += t;
    }
    /* core size: slide beads down, rebuild partition */
    long coresz = 0;
    {
        long bsum = 0;
        for (int w = 0; w < 5; w++)
            for (int q = 0; q < k[w]; q++) bsum += 5L * q + w;
        coresz = bsum - (long)B * (B - 1) / 2;
    }
    if (csum != 0 || N != coresz + 5 * msum) nbadcons++;

    int xi = 0, p5 = 1;
    long xv[9] = {c[1], c[2], c[3], c[4], mq[0], mq[1], mq[2], mq[3], mq[4]};
    for (int t = 0; t < 9; t++) { xi += mod5(xv[t]) * p5; p5 *= 5; }
    cnt[(size_t)cell * NX + xi]++;
    cellsz[cell]++;
    g1hist[g1]++;
    ncount++;

    if (docheck) {
        if (nkeys == keycap) { keycap = keycap ? 2 * keycap : (1 << 20); keys = realloc(keys, keycap * 8); }
        uint64_t key = 0;
        for (int w = 1; w < 5; w++) key = key * 64 + (uint64_t)(c[w] + 32);
        for (int w = 0; w < 5; w++) key = key * 64 + (uint64_t)mq[w];
        keys[nkeys++] = key;
    }
}

static void gen(int rem, int maxp, int depth) {
    if (rem == 0) { leaf(depth); return; }
    int top = rem < maxp ? rem : maxp;
    for (int p = top; p >= 1; p--) {
        lam[depth + 1] = p;
        gen(rem - p, p, depth + 1);
    }
}

static int cmpu64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return x < y ? -1 : x > y;
}

/* T[NX][5]: in -> class-size vectors per form, in place */
static void transform(int32_t *T) {
    int stride = 1;
    for (int t = 0; t < 9; t++) {
        for (int base = 0; base < NX; base++) {
            if ((base / stride) % 5 != 0) continue;
            int32_t v[5][5], w[5][5];
            for (int xt = 0; xt < 5; xt++) memcpy(v[xt], T + 5L * (base + xt * stride), 20);
            for (int a = 0; a < 5; a++)
                for (int kk = 0; kk < 5; kk++) {
                    int32_t s = 0;
                    for (int xt = 0; xt < 5; xt++) s += v[xt][(kk - a * xt + 25) % 5];
                    w[a][kk] = s;
                }
            for (int a = 0; a < 5; a++) memcpy(T + 5L * (base + a * stride), w[a], 20);
        }
        stride *= 5;
    }
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s N [check]\n", argv[0]); return 1; }
    N = atoi(argv[1]);
    docheck = (argc > 2 && strcmp(argv[2], "check") == 0);
    cnt = calloc((size_t)25 * NX, sizeof(uint32_t));
    gen(N, N, 0);
    printf("N=%d partitions=%llu consistency_failures=%llu\n", N, (unsigned long long)ncount,
           (unsigned long long)nbadcons);
    printf("g1 histogram:");
    for (int j = 0; j < 5; j++) printf(" %llu", (unsigned long long)g1hist[j]);
    printf("\ncell sizes (g1,g2):\n");
    uint64_t cmin = UINT64_MAX, cmax = 0;
    for (int c = 0; c < 25; c++) {
        printf("  (%d,%d) %llu\n", c / 5, c % 5, (unsigned long long)cellsz[c]);
        if (cellsz[c] < cmin) cmin = cellsz[c];
        if (cellsz[c] > cmax) cmax = cellsz[c];
    }
    printf("cells: min=%llu max=%llu\n", (unsigned long long)cmin, (unsigned long long)cmax);

    if (docheck) {
        /* p(n) table */
        uint64_t p[MAXN + 1]; memset(p, 0, sizeof p); p[0] = 1;
        for (int part = 1; part <= MAXN; part++)
            for (int s = part; s <= MAXN; s++) p[s] += p[s - part];
        qsort(keys, nkeys, 8, cmpu64);
        uint64_t groups = 0, bad = 0;
        for (uint64_t i = 0; i < nkeys;) {
            uint64_t j = i;
            while (j < nkeys && keys[j] == keys[i]) j++;
            uint64_t key = keys[i], expect = 1;
            for (int w = 0; w < 5; w++) { expect *= p[key & 63]; key >>= 6; }
            if (expect != j - i) bad++;
            groups++;
            i = j;
        }
        printf("abacus check: %llu (charge,quotient-size) groups, %llu with multiplicity != prod p(m_r)\n",
               (unsigned long long)groups, (unsigned long long)bad);
    }

    int32_t *T = malloc((size_t)NX * 5 * sizeof(int32_t));
    int32_t *G = calloc((size_t)NX * 5, sizeof(int32_t));
    int32_t *spread = calloc(NX, sizeof(int32_t));
    uint8_t *ncellequi = calloc(NX, 1);
    for (int c = 0; c < 25; c++) {
        memset(T, 0, (size_t)NX * 5 * sizeof(int32_t));
        for (int x = 0; x < NX; x++) T[5L * x] = (int32_t)cnt[(size_t)c * NX + x];
        transform(T);
        for (int a = 0; a < NX; a++) {
            int32_t mn = T[5L * a], mx = mn;
            for (int kk = 0; kk < 5; kk++) {
                int32_t v = T[5L * a + kk];
                G[5L * a + kk] += v;
                if (v < mn) mn = v;
                if (v > mx) mx = v;
            }
            if (mx - mn > spread[a]) spread[a] = mx - mn;
            if (mx == mn) ncellequi[a]++;
        }
    }
    /* brute-force cross-check of the transform on sampled forms */
    {
        int nz = 0;
        int *nzc = malloc(sizeof(int) * 25 * 200000), *nzx = malloc(sizeof(int) * 25 * 200000);
        for (int c = 0; c < 25; c++)
            for (int x = 0; x < NX; x++)
                if (cnt[(size_t)c * NX + x] && nz < 25 * 200000) { nzc[nz] = c; nzx[nz] = x; nz++; }
        uint64_t seed = 12345; int mism = 0, ns = 3000;
        int32_t *cellT = malloc(sizeof(int32_t) * 125);
        for (int smp = 0; smp < ns; smp++) {
            seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
            int a = (int)((seed >> 33) % (NX - 1)) + 1;
            int ad[9]; int t = a; for (int i = 0; i < 9; i++) { ad[i] = t % 5; t /= 5; }
            memset(cellT, 0, sizeof(int32_t) * 125);
            for (int e = 0; e < nz; e++) {
                int x = nzx[e], v = 0;
                for (int i = 0; i < 9; i++) { v += ad[i] * (x % 5); x /= 5; }
                cellT[nzc[e] * 5 + v % 5] += cnt[(size_t)nzc[e] * NX + nzx[e]];
            }
            int32_t gg[5] = {0}, sp = 0; int ne = 0;
            for (int c = 0; c < 25; c++) {
                int32_t mn = cellT[c * 5], mx = mn;
                for (int kk = 0; kk < 5; kk++) { int32_t v = cellT[c * 5 + kk]; gg[kk] += v; if (v < mn) mn = v; if (v > mx) mx = v; }
                if (mx - mn > sp) sp = mx - mn;
                if (mx == mn) ne++;
            }
            for (int kk = 0; kk < 5; kk++) if (gg[kk] != G[5L * a + kk]) { mism++; break; }
            if (sp != spread[a] || ne != ncellequi[a]) mism++;
        }
        printf("brute-force cross-check of transform: %d sampled forms, %d mismatches (nonzero (cell,x) entries: %d)\n", ns, mism, nz);
    }
    uint64_t nglob = 0, nall = 0, hist_ncell[26] = {0};
    int32_t M = INT32_MAX; int Ma = -1;
    for (int a = 1; a < NX; a++) {
        int32_t *g = G + 5L * a;
        int eq = (g[0] == g[1] && g[1] == g[2] && g[2] == g[3] && g[3] == g[4]);
        if (ncellequi[a] == 25) nall++;
        hist_ncell[ncellequi[a]]++;
        if (eq) {
            nglob++;
            if (spread[a] < M) { M = spread[a]; Ma = a; }
        }
    }
    printf("forms globally equidistributed: %llu (of %d)\n", (unsigned long long)nglob, NX - 1);
    printf("forms equidistributed in every cell: %llu\n", (unsigned long long)nall);
    printf("histogram of #cells where the form is equidistributed:");
    for (int i = 0; i <= 25; i++) if (hist_ncell[i]) printf(" %d:%llu", i, (unsigned long long)hist_ncell[i]);
    printf("\n");
    if (Ma >= 0) {
        printf("margin M = %d, attained e.g. at a = (", M);
        int t = Ma;
        for (int i = 0; i < 9; i++) { printf("%d%s", t % 5, i < 8 ? "," : ")\n"); t /= 5; }
        uint64_t nM = 0;
        for (int a = 1; a < NX; a++) {
            int32_t *g = G + 5L * a;
            if (g[0] == g[1] && g[1] == g[2] && g[2] == g[3] && g[3] == g[4] && spread[a] == M) nM++;
        }
        printf("forms attaining M: %llu\n", (unsigned long long)nM);
    }
    return 0;
}
