/* Enumerate t-cores by charge vectors c (sum 0), size = (t/2) sum c^2 + sum k c_k.
   Usage: cores t n histfile > cores.txt
   stdout: "size c_0 ... c_{t-1}" for every core with size <= n and size = n mod t.
   histfile: "size count" for all sizes 0..n (for checking against the t-core generating function). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

static int t, n;
static double R, dl[64];
static int c[64];
static long hist[200000];

static void rec(int k, int sum, double partial) {
    if (k == t - 1) {
        c[k] = -sum;
        long sq = 0, lin = 0;
        for (int i = 0; i < t; i++) { sq += (long)c[i] * c[i]; lin += (long)i * c[i]; }
        long two = t * sq + 2 * lin;
        if (two % 2) { fprintf(stderr, "odd size?\n"); exit(1); }
        long size = two / 2;
        if (size < 0) { fprintf(stderr, "negative size?\n"); exit(1); }
        if (size <= n) {
            hist[size]++;
            if ((n - size) % t == 0) {
                printf("%ld", size);
                for (int i = 0; i < t; i++) printf(" %d", c[i]);
                printf("\n");
            }
        }
        return;
    }
    double rem = R - partial;
    if (rem < -1e-9) return;
    if (rem < 0) rem = 0;
    double r = sqrt(rem);
    int lo = (int)ceil(-dl[k] - r - 1e-9), hi = (int)floor(-dl[k] + r + 1e-9);
    for (int v = lo; v <= hi; v++) {
        c[k] = v;
        double d = v + dl[k];
        rec(k + 1, sum + v, partial + d * d);
    }
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: cores t n histfile\n"); return 1; }
    t = atoi(argv[1]); n = atoi(argv[2]);
    double s2 = 0;
    for (int k = 0; k < t; k++) { dl[k] = (k - (t - 1) / 2.0) / t; s2 += dl[k] * dl[k]; }
    /* size = (t/2) sum (c_k+dl_k)^2 - (t/2) sum dl_k^2 when sum c = 0 */
    R = (n + (t / 2.0) * s2) / (t / 2.0) + 1e-6;
    rec(0, 0, 0.0);
    FILE *h = fopen(argv[3], "w");
    for (int s = 0; s <= n; s++) fprintf(h, "%d %ld\n", s, hist[s]);
    fclose(h);
    return 0;
}
