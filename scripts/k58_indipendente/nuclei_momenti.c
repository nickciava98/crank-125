/* argv: t n outfile. stdin: K, then K rows a_1..a_{t-1} (a_0 = 0).
   For each a: uint8 array [J+1][t*t][NT] with NT = 1 + (t-1) + (t-1)t/2:
   moments mod t of (1, c_i, c_i c_k (i<=k)) for i,k = 1..t-1 over t-cores of size n - t*j with a.c == r mod t^2. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static int t, n, M, J;
static long long c[8];
static double R2;
static signed char *CS; static short *JS; static long long ncap, nc = 0;

static void rec(int k, long long S, double Q) {
  if (k == t - 1) {
    c[k] = -S;
    long long sq = 0, lin = 0;
    for (int i = 0; i < t; i++) { sq += c[i] * c[i]; lin += (long long)i * c[i]; }
    long long size = ((long long)t * sq + 2 * lin) / 2;
    if (size > n || (n - size) % t) return;
    if (nc >= ncap) { ncap *= 2; CS = realloc(CS, ncap * 8); JS = realloc(JS, ncap * sizeof(short)); }
    for (int i = 1; i < t; i++) CS[nc * 8 + i] = (signed char)c[i];
    JS[nc] = (short)((n - size) / t); nc++;
    return;
  }
  double T = -(double)S;
  for (int i = k; i < t; i++) T += (double)i / t;
  double m = t - k - 1;
  double A = (m + 1) / m, B = -2 * T / m, C = T * T / m - (R2 - Q);
  double disc = B * B - 4 * A * C;
  if (disc < 0) return;
  double sd = sqrt(disc);
  long long lo = (long long)ceil((-B - sd) / (2 * A) - (double)k / t - 1e-6);
  long long hi = (long long)floor((-B + sd) / (2 * A) - (double)k / t + 1e-6);
  for (long long v = lo; v <= hi; v++) {
    c[k] = v; double y = v + (double)k / t;
    rec(k + 1, S + v, Q + y * y);
  }
}

int main(int argc, char **argv) {
  t = atoi(argv[1]); n = atoi(argv[2]); M = t * t; J = n / t;
  int NT = 1 + (t - 1) + (t - 1) * t / 2;
  double s = 0; for (int r = 0; r < t; r++) s += (double)r * r;
  R2 = (2.0 / t) * (n + s / (2.0 * t)) + 1e-6;
  ncap = 1 << 20; CS = malloc(ncap * 8); JS = malloc(ncap * sizeof(short));
  rec(0, 0, 0.0);
  long long *start = calloc(J + 2, sizeof(long long));
  for (long long i = 0; i < nc; i++) start[JS[i] + 1]++;
  for (int j = 0; j <= J; j++) start[j + 1] += start[j];
  signed char *CS2 = malloc(nc * 8); long long *pos = malloc((J + 1) * sizeof(long long));
  memcpy(pos, start, (J + 1) * sizeof(long long));
  for (long long i = 0; i < nc; i++) { memcpy(CS2 + 8 * pos[JS[i]], CS + 8 * i, 8); pos[JS[i]]++; }
  free(CS); free(JS);
  int ncls = 1; for (int i = 1; i < t; i++) ncls *= t;
  unsigned char *mom = malloc((size_t)ncls * NT);
  for (int cl = 0; cl < ncls; cl++) {
    int cm[8], x = cl;
    for (int i = 1; i < t; i++) { cm[i] = x % t; x /= t; }
    unsigned char *q = mom + (size_t)cl * NT; int p = 0; q[p++] = 1;
    for (int i = 1; i < t; i++) q[p++] = cm[i];
    for (int i = 1; i < t; i++) for (int k = i; k < t; k++) q[p++] = (cm[i] * cm[k]) % t;
  }
  int *cls = malloc(nc * sizeof(int));
  for (long long i = 0; i < nc; i++) {
    int x = 0, mul = 1;
    for (int i2 = 1; i2 < t; i2++) { int v = ((CS2[8 * i + i2] % t) + t) % t; x += v * mul; mul *= t; }
    cls[i] = x;
  }
  fprintf(stderr, "cores used: %lld\n", nc);
  int K; if (scanf("%d", &K) != 1) return 1;
  FILE *fo = fopen(argv[3], "wb");
  unsigned int *acc = malloc(sizeof(unsigned int) * (size_t)(J + 1) * M * NT);
  unsigned char *ob = malloc((size_t)(J + 1) * M * NT);
  for (int kk = 0; kk < K; kk++) {
    int a[8]; a[0] = 0;
    for (int i = 1; i < t; i++) if (scanf("%d", &a[i]) != 1) return 1;
    memset(acc, 0, sizeof(unsigned int) * (size_t)(J + 1) * M * NT);
    for (int j = 0; j <= J; j++) {
      unsigned int *aj = acc + (size_t)j * M * NT;
      for (long long i = start[j]; i < start[j + 1]; i++) {
        const signed char *cc = CS2 + 8 * i;
        int d = 0; for (int i2 = 1; i2 < t; i2++) d += a[i2] * cc[i2];
        d %= M; if (d < 0) d += M;
        unsigned int *dst = aj + (size_t)d * NT; const unsigned char *src = mom + (size_t)cls[i] * NT;
        for (int p = 0; p < NT; p++) dst[p] += src[p];
      }
    }
    for (size_t p = 0; p < (size_t)(J + 1) * M * NT; p++) ob[p] = acc[p] % t;
    fwrite(ob, 1, (size_t)(J + 1) * M * NT, fo);
    if (kk % 50 == 0) { fprintf(stderr, "a %d/%d\n", kk, K); fflush(fo); }
  }
  fclose(fo);
  return 0;
}
