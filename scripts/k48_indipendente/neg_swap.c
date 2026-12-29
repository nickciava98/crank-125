/* sigma.c N [dump]  -- Lemma Sigma: enumerates partitions of N, cell (c1,c2), 5-quotient.
   Mode check: per cell, sorted array of 64-bit quotient hashes (if N<=80) + additive
   multiset hashes (two independent 64-bit mixers); compares c1=1..4 against c1=0. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int N, DUMP;
static int lam[256];
static long long total;
static long long cnt[5][5];
static uint64_t sumA[5][5], sumB[5][5];
static uint64_t *arr[5][5];
static long long cap[5][5], len_[5][5];
static int STORE;

static int fdiv(int a, int b) { int q = a / b; if ((a % b != 0) && ((a < 0) != (b < 0))) q--; return q; }
static int pmod(long long a, int b) { long long r = a % b; return (int)(r < 0 ? r + b : r); }

static uint64_t mix(uint64_t z) {
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void visit(int m) {
    int r[5] = {0, 0, 0, 0, 0};
    for (int i = 1; i <= m; i++) {
        int L = lam[i], full = L / 5, rem = L % 5;
        for (int k = 0; k < 5; k++) r[k] += full;
        for (int j = 1; j <= rem; j++) r[pmod(j - i, 5)]++;
    }
    int c1 = pmod(2LL * r[1] - r[2] + r[3] - 2LL * r[4], 5);
    long long s = r[0];
    for (int i = 0; i < 5; i++) s -= (long long)r[i] * r[i] - (long long)r[i] * r[(i + 1) % 5];
    int s5 = pmod(s, 5);
    long long t = 0;
    int d[5] = {0, 0, 0, 0, 0}, dummy[5];
    for (int j = 1; j <= m; j++) { int x = lam[j] - j; t += (long long)x * fdiv(x, 5); d[pmod(x, 5)]++; }
    for (int k = 1; k <= 5; k++) { int y = -m - k; dummy[pmod(y, 5)] = fdiv(y, 5); }
    for (int i = 1; i <= 4; i++) t -= (long long)i * ((long long)d[i] * (d[i] + 1) / 2 + (long long)d[i] * dummy[i]);
    int c3 = pmod(t, 5);
    int c2 = (s5 == 0) ? pmod(r[2] - r[3], 5) : c3; { int tmp_ = c1; c1 = c2; c2 = tmp_; }

    int B = 5 * ((m + 4) / 5); if (m == 0) B = 5;
    int lv[5][256], nb[5] = {0, 0, 0, 0, 0};
    for (int i = 1; i <= B; i++) { int b = (i <= m ? lam[i] : 0) + B - i; lv[b % 5][nb[b % 5]++] = b / 5; }
    /* levels per runner are in descending order */
    uint64_t hA = 0x1234567ULL, hB = 0xabcdef987ULL;
    char qs[1024]; int qp = 0;
    for (int rr = 0; rr < 5; rr++) {
        int c = nb[rr];
        for (int t2 = 0; t2 < c; t2++) {
            int part = lv[rr][t2] - (c - 1 - t2);
            if (part > 0) {
                hA = mix(hA ^ (uint64_t)part); hB = mix(hB + 0x51ed27ULL * (uint64_t)part + 7);
                if (DUMP) qp += sprintf(qs + qp, qp && qs[qp - 1] != '|' ? ",%d" : "%d", part);
            }
        }
        hA = mix(hA ^ 0xffffULL); hB = mix(hB + 0x3c3c3cULL);
        if (DUMP && rr < 4) qs[qp++] = '|';
    }
    qs[qp] = 0;
    if (DUMP) {
        for (int i = 1; i <= m; i++) printf(i > 1 ? ",%d" : "%d", lam[i]);
        printf(" %d %d %d %d %s\n", c1, c2, s5, c3, qs);
    }
    total++;
    cnt[c1][c2]++;
    sumA[c1][c2] += mix(hA); sumB[c1][c2] += mix(hB ^ 0x77ULL);
    if (STORE) {
        if (len_[c1][c2] == cap[c1][c2]) { cap[c1][c2] = cap[c1][c2] ? 2 * cap[c1][c2] : 1024; arr[c1][c2] = realloc(arr[c1][c2], cap[c1][c2] * 8); }
        arr[c1][c2][len_[c1][c2]++] = hA ^ (hB << 1);
    }
}

static void gen(int rest, int maxp, int m) {
    if (rest == 0) { visit(m); return; }
    for (int p = (rest < maxp ? rest : maxp); p >= 1; p--) { lam[m + 1] = p; gen(rest - p, p, m + 1); }
}

static int cmpu(const void *a, const void *b) { uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return x < y ? -1 : x > y; }

int main(int argc, char **argv) {
    N = atoi(argv[1]); DUMP = argc > 2; STORE = N <= 80 && !DUMP;
    gen(N, N, 0);
    if (DUMP) return 0;
    int ok_size = 1, ok_add = 1, ok_sort = 1;
    for (int a = 0; a < 5; a++) for (int b = 0; b < 5; b++) {
        if (cnt[a][b] * 25 != total) ok_size = 0;
        if (STORE) qsort(arr[a][b], len_[a][b], 8, cmpu);
    }
    for (int c2 = 0; c2 < 5; c2++) for (int c1 = 1; c1 < 5; c1++) {
        if (sumA[c1][c2] != sumA[0][c2] || sumB[c1][c2] != sumB[0][c2] || cnt[c1][c2] != cnt[0][c2]) ok_add = 0;
        if (STORE && (len_[c1][c2] != len_[0][c2] || memcmp(arr[c1][c2], arr[0][c2], 8 * len_[0][c2]))) ok_sort = 0;
    }
    printf("n=%d p(n)=%lld celle_tutte_p/25=%s Sigma_hash_additivo=%s Sigma_hash_ordinati=%s\n", N, total,
           ok_size ? "PASS" : "FAIL", ok_add ? "PASS" : "FAIL", STORE ? (ok_sort ? "PASS" : "FAIL") : "n/a");
    printf(" conteggi per cella (riga c1, colonne c2):\n");
    for (int a = 0; a < 5; a++) { printf("  c1=%d:", a); for (int b = 0; b < 5; b++) printf(" %lld", cnt[a][b]); printf("\n"); }
    return 0;
}
