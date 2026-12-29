/* Row 6, Theorem G for 121 at level 11: dump the t-cores of size n - t j (j = 0..n/t).
   t-cores <-> charge vectors c in Z^t, sum c = 0, |core| = (t/2) sum c_i^2 + sum i c_i.
   Record: int16 j, int16 c_0, ..., int16 c_{t-1}.   Usage: cores_dump t n out.bin */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static int t, n;
static long c[16], ncores;
static FILE *f;
static void rec(int i, long s, long lin, long sq) {
    if (i == t) {
        long c0 = -s, size2 = (long)t * (sq + c0 * c0) + 2 * lin;
        if (size2 % 2) return;
        long size = size2 / 2;
        if (size > n || (n - size) % t) return;
        short r[17];
        r[0] = (short)((n - size) / t); r[1] = (short)c0;
        for (int k = 1; k < t; k++) r[k + 1] = (short)c[k];
        fwrite(r, sizeof(short), t + 1, f); ncores++;
        return;
    }
    double B = n + (double)(t - 1) * t * (2 * t - 1) / 6.0 / (2.0 * t), part = 0;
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
    if (argc < 4) { fprintf(stderr, "usage: cores_dump t n out.bin\n"); return 1; }
    t = atoi(argv[1]); n = atoi(argv[2]); f = fopen(argv[3], "wb");
    rec(1, 0, 0, 0); fclose(f);
    fprintf(stderr, "t=%d n=%d cores %ld\n", t, n, ncores);
    return 0;
}
