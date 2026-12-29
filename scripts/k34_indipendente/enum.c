// Enumerazione esaustiva delle partizioni di n: leggi di K_F e K_rw.
// Uso: ./enum n nthreads out_F out_RW
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define OFF 400
#define MAXN 300
#define R 10
#define NCF 1250
#define NCR 78125

static int N;
static int CNT[5][OFF + MAXN + 8];
static int64_t LEV[5][OFF + MAXN + 8];
static int CORE_R[21 * 21 * 21 * 21];   // codice r mod 5, -1 se non calcolato
static int CORE_SZ[21 * 21 * 21 * 21];
static int next_k;
static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
static uint64_t *GF, *GR;

static void build_core_table(void) {
    int c[5];
    for (int idx = 0; idx < 21 * 21 * 21 * 21; idx++) {
        int t = idx, s = 0;
        for (int j = 0; j < 4; j++) { c[j] = t % 21 - R; t /= 21; s += c[j]; }
        c[4] = -s;
        CORE_R[idx] = -1;
        if (c[4] < -R || c[4] > R) continue;
        int M = 20, B = 5 * M, beads[200], nb = 0;
        // posizioni occupate, in ordine decrescente
        int occ[600]; memset(occ, 0, sizeof occ);
        for (int j = 0; j < 5; j++) for (int q = 0; q < M + c[j]; q++) occ[j + 5 * q] = 1;
        for (int x = 599; x >= 0; x--) if (occ[x]) beads[nb++] = x;
        if (nb != B) { fprintf(stderr, "perle %d\n", nb); exit(1); }
        int lam[200], sz = 0;
        for (int i = 1; i <= B; i++) { lam[i - 1] = beads[i - 1] + i - B; sz += lam[i - 1]; }
        int r[5] = {0, 0, 0, 0, 0};
        for (int i = 1; i <= B && lam[i - 1] > 0; i++)
            for (int j = 1; j <= lam[i - 1]; j++) r[(((j - i) % 5) + 5) % 5]++;
        int code = 0;
        for (int k = 0; k < 5; k++) code = code * 5 + r[k] % 5;
        CORE_R[idx] = code;
        CORE_SZ[idx] = sz;
    }
}

typedef struct {
    int a[MAXN + 2];
    int cnt[5];
    int64_t lev[5];
    uint64_t f[NCF];
    uint64_t *rw;
} St;

static inline void interval(int lo, int hi, int *nj, int64_t *lj) {
    if (lo > hi) return;
    for (int j = 0; j < 5; j++) {
        nj[j] += CNT[j][hi + 1] - CNT[j][lo];
        lj[j] += LEV[j][hi + 1] - LEV[j][lo];
    }
}

static void leaf(St *S, int p, int sum) {
    int r = N - sum;
    int ell = p + r;
    int om = r, flag = (r == 0);
    int l1 = p ? S->a[0] : 1;
    int g;
    if (r == 0) g = p;
    else { int lo = 0, hi = p; while (lo < hi) { int mid = (lo + hi) / 2; if (S->a[mid] > r) lo = mid + 1; else hi = mid; } g = lo; }
    S->f[(((flag * 5 + l1 % 5) * 5 + ell % 5) * 5 + om % 5) * 5 + g % 5]++;

    int B = 5 * ((ell + 4) / 5);
    int nj[5]; int64_t lj[5];
    for (int j = 0; j < 5; j++) { nj[j] = S->cnt[j]; lj[j] = S->lev[j]; }
    interval(OFF - ell + 1, OFF - p, nj, lj);   // le parti uguali a 1
    interval(OFF - B, OFF - ell - 1, nj, lj);   // le parti nulle fino a B
    int D = (OFF - B) / 5;
    int64_t s = 0, w = 0;
    int idx = 0, mul = 1;
    for (int j = 0; j < 5; j++) {
        int64_t m = lj[j] - (int64_t)nj[j] * D - (int64_t)nj[j] * (nj[j] - 1) / 2;
        s += m; w += j * m;
        if (j < 4) { idx += (nj[j] - B / 5 + R) * mul; mul *= 21; }
    }
    int code = CORE_R[idx];
    if (code < 0 || CORE_SZ[idx] + 5 * s != N) { fprintf(stderr, "incoerenza nucleo\n"); exit(1); }
    S->rw[(s % 5) * 15625 + code * 5 + (w % 5)]++;
}

static void rec(St *S, int p, int sum, int maxp) {
    leaf(S, p, sum);
    int rem = N - sum;
    int top = maxp < rem ? maxp : rem;
    for (int x = top; x >= 2; x--) {
        int b = x - (p + 1) + OFF, j = b % 5;
        S->a[p] = x; S->cnt[j]++; S->lev[j] += b / 5;
        rec(S, p + 1, sum + x, x);
        S->cnt[j]--; S->lev[j] -= b / 5;
    }
}

static void *worker(void *arg) {
    St *S = calloc(1, sizeof(St));
    S->rw = calloc(NCR, sizeof(uint64_t));
    for (;;) {
        pthread_mutex_lock(&mtx);
        int k = next_k++;
        pthread_mutex_unlock(&mtx);
        if (k > N) break;
        if (k == 1) { leaf(S, 0, 0); continue; }   // solo parti 1
        int b = k - 1 + OFF, j = b % 5;
        S->a[0] = k; S->cnt[j]++; S->lev[j] += b / 5;
        rec(S, 1, k, k);
        S->cnt[j]--; S->lev[j] -= b / 5;
    }
    pthread_mutex_lock(&mtx);
    for (int i = 0; i < NCF; i++) GF[i] += S->f[i];
    for (int i = 0; i < NCR; i++) GR[i] += S->rw[i];
    pthread_mutex_unlock(&mtx);
    return NULL;
}

int main(int argc, char **argv) {
    N = atoi(argv[1]);
    int T = atoi(argv[2]);
    for (int j = 0; j < 5; j++) { CNT[j][0] = 0; LEV[j][0] = 0; }
    for (int x = 0; x < OFF + MAXN + 7; x++)
        for (int j = 0; j < 5; j++) {
            CNT[j][x + 1] = CNT[j][x] + (x % 5 == j);
            LEV[j][x + 1] = LEV[j][x] + (x % 5 == j ? x / 5 : 0);
        }
    build_core_table();
    GF = calloc(NCF, sizeof(uint64_t)); GR = calloc(NCR, sizeof(uint64_t));
    next_k = 1;
    pthread_t th[16];
    for (int t = 0; t < T; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < T; t++) pthread_join(th[t], NULL);
    FILE *fo = fopen(argv[3], "w");
    for (int i = 0; i < NCF; i++) if (GF[i]) {
        int c[5], t = i; for (int q = 4; q >= 0; q--) { c[q] = t % 5; t /= 5; }
        fprintf(fo, "%d %d %d %d %d %llu\n", c[0], c[1], c[2], c[3], c[4], (unsigned long long)GF[i]);
    }
    fclose(fo);
    fo = fopen(argv[4], "w");
    for (int i = 0; i < NCR; i++) if (GR[i]) {
        int c[7], t = i; for (int q = 6; q >= 0; q--) { c[q] = t % 5; t /= 5; }
        fprintf(fo, "%d %d %d %d %d %d %d %llu\n", c[0], c[1], c[2], c[3], c[4], c[5], c[6], (unsigned long long)GR[i]);
    }
    fclose(fo);
    return 0;
}
