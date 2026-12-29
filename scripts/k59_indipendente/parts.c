/* Enumerate all partitions of n; for each compute t-core charges c_k and t-quotient sizes m_k
   (abacus: beads at lam_i - i on wire (lam_i - i) mod t), and for each (a,b) pair count
   s = sum a_k c_k + sum b_k m_k mod t.
   Usage: parts t n pairsfile [lam1_lo lam1_hi] [dump]
   pairsfile: one pair per line, 2t integers a_0..a_{t-1} b_0..b_{t-1}.
   Output: total, size-check failures, and per pair the t class counts.
   dump: also print every partition as "parts | c | m". */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXT 16
#define MAXN 400
#define MAXP 64

static int t, n, npairs, dump;
static int A[MAXP][MAXT], B[MAXP][MAXT];
static long long hist[MAXP][MAXT];
static long long total, badsize;
static int cnt[MAXT];
static long long mm[MAXT];
static int vac[MAXN + 2][MAXT];
static int wire_of[3 * MAXN + 10]; /* wire_of[pos + OFF] */
#define OFF (MAXN + 5)
static int lam[MAXN + 2];

static void leaf(int L, int v) {
    long long m2[MAXT];
    int c[MAXT];
    memcpy(m2, mm, sizeof(long long) * t);
    int x = v - L; /* last bead */
    for (int d = 1; d <= v; d++) { int w = wire_of[x - d + OFF]; m2[w] += cnt[w]; }
    for (int k = 0; k < t; k++) c[k] = cnt[k] - vac[L][k];
    total++;
    long long sq = 0, lin = 0, sm = 0;
    for (int k = 0; k < t; k++) { sq += (long long)c[k] * c[k]; lin += (long long)k * c[k]; sm += m2[k]; }
    if ((t * sq + 2 * lin) / 2 + t * sm != n) badsize++;
    for (int q = 0; q < npairs; q++) {
        long long s = 0;
        for (int k = 0; k < t; k++) s += (long long)A[q][k] * c[k] + (long long)B[q][k] * m2[k];
        s %= t; if (s < 0) s += t;
        hist[q][s]++;
    }
    if (dump) {
        for (int i = 1; i <= L; i++) printf("%d ", lam[i]);
        printf("|");
        for (int k = 0; k < t; k++) printf(" %d", c[k]);
        printf(" |");
        for (int k = 0; k < t; k++) printf(" %lld", m2[k]);
        printf("\n");
    }
}

/* part i (value v) placed: bead at v - i counted in cnt; rem = remaining sum */
static void rec(int i, int v, int rem) {
    if (rem == 0) { leaf(i, v); return; }
    long long saved[MAXT];
    memcpy(saved, mm, sizeof(long long) * t);
    int wstart = v < rem ? v : rem;
    for (int w = v - 1; w >= wstart; w--) { int g = wire_of[w - i + OFF]; mm[g] += cnt[g]; }
    for (int w = wstart; w >= 1; w--) {
        if (w < wstart) { int g = wire_of[w - i + OFF]; mm[g] += cnt[g]; }
        int wb = wire_of[w - (i + 1) + OFF];
        cnt[wb]++;
        lam[i + 1] = w;
        rec(i + 1, w, rem - w);
        cnt[wb]--;
    }
    memcpy(mm, saved, sizeof(long long) * t);
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: parts t n pairsfile [lo hi] [dump]\n"); return 1; }
    t = atoi(argv[1]); n = atoi(argv[2]);
    int lo = 1, hi = n;
    if (argc >= 6) { lo = atoi(argv[4]); hi = atoi(argv[5]); }
    dump = argc >= 7 && strcmp(argv[6], "dump") == 0;
    FILE *f = fopen(argv[3], "r");
    if (!f) { perror("pairs"); return 1; }
    npairs = 0;
    while (npairs < MAXP) {
        int ok = 1;
        for (int k = 0; k < t && ok; k++) ok = fscanf(f, "%d", &A[npairs][k]) == 1;
        for (int k = 0; k < t && ok; k++) ok = fscanf(f, "%d", &B[npairs][k]) == 1;
        if (!ok) break;
        npairs++;
    }
    fclose(f);
    for (int pos = -OFF; pos < 2 * MAXN + 5; pos++) wire_of[pos + OFF] = ((pos % t) + t) % t;
    for (int L = 0; L <= n + 1; L++) {
        for (int k = 0; k < t; k++) vac[L][k] = 0;
        for (int x = -L; x <= -1; x++) vac[L][wire_of[x + OFF]]++;
    }
    for (int w = hi; w >= lo; w--) {
        int wb = wire_of[w - 1 + OFF];
        cnt[wb]++;
        lam[1] = w;
        rec(1, w, n - w);
        cnt[wb]--;
    }
    printf("total %lld badsize %lld\n", total, badsize);
    for (int q = 0; q < npairs; q++) {
        printf("pair %d:", q);
        for (int r = 0; r < t; r++) printf(" %lld", hist[q][r]);
        printf("\n");
    }
    return 0;
}
