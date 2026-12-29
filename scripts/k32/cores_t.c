/* Row 6, Theorem G for t^3 (t = 7: 343 at n = 2301; t = 5 is the control at n = 124).
   t-cores <-> charge vectors c in Z^t, sum c = 0, |core| = (t/2) sum c_i^2 + sum i c_i.
   Only cores of size n - t j (j = 0..J) matter.  Bin v = (c_1, ..., c_{t-1}) mod t (index base t).
   Mode "count":  out[j][v] = number of cores (uint32).
   Mode "char":   out[j][v] = sum over cores in the bin of g^(a.c mod M) mod P (uint32), a given mod M with a_0 = 0.
   Usage: cores_t count t n out.bin
          cores_t char  t n M P g a_1,...,a_{t-1} out.bin */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>

static int t, n, J, nb, M, mode;
static uint64_t P, *pw;
static long a[16];
static uint32_t *out;
static long c[16];
static long ncores;

static void rec(int i, long s, long lin, long sq) {
    /* coordinates 1..t-1 chosen up to i-1; s = sum, lin = sum i c_i, sq = sum c_i^2 */
    if (i == t) {
        long c0 = -s;
        long q = sq + c0 * c0;
        long size2 = (long)t * q + 2 * lin;       /* 2 |core| */
        if (size2 % 2) return;
        long size = size2 / 2;
        if (size > n || (n - size) % t) return;
        long j = (n - size) / t;
        long v = 0;
        for (int k = t - 1; k >= 1; k--) v = v * t + (((c[k] % t) + t) % t);
        ncores++;
        if (mode == 0) out[j * nb + v]++;
        else {
            long e = 0;
            for (int k = 1; k < t; k++) e += a[k] * c[k];
            e %= M; if (e < 0) e += M;
            uint64_t x = out[j * nb + v] + pw[e];
            out[j * nb + v] = (uint32_t)(x % P);
        }
        return;
    }
    /* bound: (t/2) sum (c_k + k/t)^2 <= n + sum k^2/(2t); prune on the partial sum of the chosen coordinates */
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

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage\n"); return 1; }
    mode = strcmp(argv[1], "count") == 0 ? 0 : 1;
    t = atoi(argv[2]); n = atoi(argv[3]); J = n / t;
    nb = 1; for (int k = 1; k < t; k++) nb *= t;
    const char *fn;
    if (mode == 1) {
        M = atoi(argv[4]); P = strtoull(argv[5], 0, 10); uint64_t g = strtoull(argv[6], 0, 10);
        char *p = argv[7]; a[0] = 0;
        for (int k = 1; k < t; k++) { a[k] = strtol(p, &p, 10); if (*p == ',') p++; }
        pw = malloc(sizeof(uint64_t) * M); pw[0] = 1;
        for (int e = 1; e < M; e++) pw[e] = pw[e - 1] * g % P;
        fn = argv[8];
    } else fn = argv[4];
    out = calloc((size_t)(J + 1) * nb, sizeof(uint32_t));
    rec(1, 0, 0, 0);
    FILE *f = fopen(fn, "wb");
    fwrite(out, sizeof(uint32_t), (size_t)(J + 1) * nb, f);
    fclose(f);
    fprintf(stderr, "t=%d n=%d cores %ld\n", t, n, ncores);
    return 0;
}
