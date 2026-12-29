/* Core side of the count-congruence (CC) lift test for Theorem G at level t^2.
   t-cores <-> charges c in Z^t, sum c = 0, |core| = (t/2) sum c_i^2 + sum i c_i (as in k32/cores_t.c).
   Only cores of size n - t j (j = 0..J) are kept.
   For every form a = (0, a_1, ..., a_{t-1}) with 0 <= a_k < t (one per line of alist), and every (j, r),
   r = a.c mod t^2, the program accumulates modulo t the moments of u = (c_1, ..., c_{t-1}) mod t:
       K = 1 + (t-1) + (t-1)t/2 entries: count, sum u_k, sum u_k u_l (k <= l, row-major).
   Output: for each form, (J+1) * t^2 * K bytes (uint8, values mod t), forms in input order.
   Usage: cmom t n alist out.bin nthreads */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <pthread.h>

static int t, n, J, T2, K, nforms, nthreads;
static long c[16];
static long ncores, cap;
static uint16_t *cj;
static int8_t *cc;          /* ncores x t charges */
static int *forms;          /* nforms x t */
static uint8_t *out;

static void push(long j) {
    if (ncores == cap) {
        cap = cap ? 2 * cap : 1 << 20;
        cj = realloc(cj, sizeof(uint16_t) * cap);
        cc = realloc(cc, (size_t)t * cap);
    }
    cj[ncores] = (uint16_t)j;
    for (int k = 0; k < t; k++) cc[(size_t)ncores * t + k] = (int8_t)c[k];
    ncores++;
}

static void rec(int i, long s, long lin, long sq) {
    if (i == t) {
        long c0 = -s;
        long q = sq + c0 * c0;
        long size2 = (long)t * q + 2 * lin;
        if (size2 % 2) return;
        long size = size2 / 2;
        if (size > n || (n - size) % t) return;
        c[0] = c0;
        for (int k = 0; k < t; k++) if (c[k] > 127 || c[k] < -127) { fprintf(stderr, "charge overflow\n"); exit(2); }
        push((n - size) / t);
        return;
    }
    double B = n + (double)(t - 1) * t * (2 * t - 1) / 6.0 / (2.0 * t);
    double part = 0;
    for (int k = 1; k < i; k++) { double d = c[k] + (double)k / t; part += 0.5 * t * d * d; }
    double r = sqrt(fmax(0.0, (B - part) * 2.0 / t)) + 1;
    long lo = (long)floor(-(double)i / t - r), hi = (long)ceil(-(double)i / t + r);
    for (long x = lo; x <= hi; x++) {
        double d = x + (double)i / t;
        if (part + 0.5 * t * d * d > B + 1e-9) continue;
        c[i] = x;
        rec(i + 1, s + x, lin + (long)i * x, sq + x * x);
    }
}

typedef struct { int id; } targ;

static void *work(void *p) {
    int id = ((targ *)p)->id;
    size_t cells = (size_t)(J + 1) * T2 * K;
    uint64_t *acc = malloc(sizeof(uint64_t) * cells);
    for (int f = id; f < nforms; f += nthreads) {
        memset(acc, 0, sizeof(uint64_t) * cells);
        const int *a = forms + (size_t)f * t;
        for (long q = 0; q < ncores; q++) {
            const int8_t *x = cc + (size_t)q * t;
            long e = 0;
            for (int k = 1; k < t; k++) e += (long)a[k] * x[k];
            e %= T2; if (e < 0) e += T2;
            uint64_t *A = acc + ((size_t)cj[q] * T2 + e) * K;
            int u[16];
            for (int k = 1; k < t; k++) { int v = x[k] % t; u[k] = v < 0 ? v + t : v; }
            A[0]++;
            int idx = 1;
            for (int k = 1; k < t; k++) A[idx++] += u[k];
            for (int k = 1; k < t; k++) for (int l = k; l < t; l++) A[idx++] += u[k] * u[l];
        }
        uint8_t *o = out + (size_t)f * cells;
        for (size_t z = 0; z < cells; z++) o[z] = (uint8_t)(acc[z] % t);
    }
    free(acc);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: cmom t n alist out.bin nthreads\n"); return 1; }
    t = atoi(argv[1]); n = atoi(argv[2]); nthreads = atoi(argv[5]);
    J = n / t; T2 = t * t; K = 1 + (t - 1) + (t - 1) * t / 2;
    FILE *fa = fopen(argv[3], "r");
    int capf = 1024; forms = malloc(sizeof(int) * t * capf); nforms = 0;
    while (1) {
        int v[16]; v[0] = 0; int ok = 1;
        for (int k = 1; k < t; k++) if (fscanf(fa, "%d", &v[k]) != 1) { ok = 0; break; }
        if (!ok) break;
        if (nforms == capf) { capf *= 2; forms = realloc(forms, sizeof(int) * t * capf); }
        memcpy(forms + (size_t)nforms * t, v, sizeof(int) * t);
        nforms++;
    }
    fclose(fa);
    rec(1, 0, 0, 0);
    fprintf(stderr, "t=%d n=%d cores %ld forms %d K=%d\n", t, n, ncores, nforms, K);
    size_t cells = (size_t)(J + 1) * T2 * K;
    out = malloc(cells * nforms);
    pthread_t th[64]; targ ta[64];
    for (int i = 0; i < nthreads; i++) { ta[i].id = i; pthread_create(&th[i], 0, work, &ta[i]); }
    for (int i = 0; i < nthreads; i++) pthread_join(th[i], 0);
    FILE *f = fopen(argv[4], "wb");
    fwrite(out, 1, cells * nforms, f);
    fclose(f);
    return 0;
}
