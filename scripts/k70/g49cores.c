/* k70 (giro 64, riga 6): 7-nuclei di taglia n - 7w (w = 1..J) per il modello di R1 dentro le celle di Garvan 49.
   Cariche c in Z^7, sum c = 0, |core| = (7/2) sum c_i^2 + sum i c_i (convenzione di ctk.cores_upto).
   r-vettore del nucleo: r_k = |c|^2/2 - sum_{i<k} c_i (verificato esatto su tutti i 7-nuclei di taglia <= 80).
   c1 = 5r1 - r2 - r3 + r4 + r5 - 5r6, s = r0 - sum_i (r_i^2 - r_i r_{i+1}) (mod 7) (Garvan 2001, Cor. 3.1; ctk.garvan49).
   Uscite: H[w][g1][v] (uint32) sui nuclei con s + w != 0 mod 7, v = (c_1..c_6 mod 7) in base 7 (c_6 cifra alta);
           C[w][g1][s] (uint64) su tutti i nuclei.
   Uso: g49cores n H.bin C.bin */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#define T 7
static long n, J; static long c[T]; static uint32_t *H; static uint64_t *C; static long R;
static const long NB = 117649;
static long mod7(long x) { x %= 7; return x < 0 ? x + 7 : x; }
static double tailmin[T + 1];
static double term(int i, long x) { return 3.5 * x * x + (double)i * x; }
static void rec(int i, long s, double part) {
    if (i == T - 1) {
        long c6 = -s; c[6] = c6;
        double sizef = part + term(6, c6);
        if (sizef > n - 7 + 1e-9) return;
        long q = 0, lin = 0;
        for (int k = 0; k < T; k++) { q += c[k] * c[k]; lin += k * c[k]; }
        long size2 = 7 * q + 2 * lin;
        if (size2 % 2) return;
        long size = size2 / 2;
        if (size > n - 7 || (n - size) % 7) return;
        long w = (n - size) / 7;
        long r[T], pre = 0;
        for (int k = 0; k < T; k++) { r[k] = q / 2 - pre; pre += c[k]; }
        long g1 = mod7(5 * r[1] - r[2] - r[3] + r[4] + r[5] - 5 * r[6]);
        long ss = r[0];
        for (int k = 0; k < T; k++) ss -= r[k] * r[k] - r[k] * r[(k + 1) % T];
        long sm = mod7(ss);
        C[(w * 7 + g1) * 7 + sm]++;
        if ((sm + w) % 7 != 0) {
            long v = 0;
            for (int k = 6; k >= 1; k--) v = v * 7 + mod7(c[k]);
            H[(w * 7 + g1) * NB + v]++;
        }
        return;
    }
    for (long x = -R; x <= R; x++) {
        double p2 = part + term(i, x);
        if (p2 + tailmin[i + 1] > n - 7 + 1e-9) continue;
        c[i] = x; rec(i + 1, s + x, p2);
    }
}
int main(int argc, char **argv) {
    n = atol(argv[1]); J = n / 7;
    R = 1; while (3.5 * R * R - 6.0 * R <= n + 1) R++;
    for (int i = 0; i < T; i++) { double m = 1e18; for (long x = -R; x <= R; x++) if (term(i, x) < m) m = term(i, x); tailmin[i] = m; }
    tailmin[T] = 0; for (int i = T - 1; i >= 0; i--) tailmin[i] += tailmin[i + 1];
    H = calloc((size_t)(J + 1) * 7 * NB, sizeof(uint32_t)); C = calloc((size_t)(J + 1) * 49, sizeof(uint64_t));
    rec(0, 0, 0.0);
    FILE *f = fopen(argv[2], "wb"); fwrite(H, sizeof(uint32_t), (size_t)(J + 1) * 7 * NB, f); fclose(f);
    f = fopen(argv[3], "wb"); fwrite(C, sizeof(uint64_t), (size_t)(J + 1) * 49, f); fclose(f);
    uint64_t tot = 0; for (long k = 0; k < (J + 1) * 49; k++) tot += C[k];
    fprintf(stderr, "n=%ld J=%ld R=%ld nuclei %llu\n", n, J, R, (unsigned long long)tot);
    return 0;
}
