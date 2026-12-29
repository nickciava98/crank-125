/* Enumerate t-cores of size <= n with size == n mod t, by charges c (sum 0).
   stdin: t n K, then K rows of t integers a_0..a_{t-1}.
   stdout: for each row k, j=0..J: M=t*t counts of a.c mod M among cores of size n-t*j. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static int t, n, K, M, J;
static long long *a;          /* K*t */
static long long *cnt;        /* K*(J+1)*M */
static long long c[8];
static long long dot[9][64];
static double R2;
static long long ncores_all = 0, ncores_used = 0;

static void rec(int k, long long S, double Q) {
  if (k == t - 1) {
    c[k] = -S;
    long long sq = 0, lin = 0;
    for (int i = 0; i < t; i++) { sq += c[i] * c[i]; lin += (long long)i * c[i]; }
    long long tw = (long long)t * sq + 2 * lin;
    if (tw % 2) { fprintf(stderr, "odd\n"); exit(1); }
    long long size = tw / 2;
    if (size > n) return;
    ncores_all++;
    if ((n - size) % t) return;
    ncores_used++;
    long long j = (n - size) / t;
    for (int r = 0; r < K; r++) {
      long long d = dot[k][r] + a[r * t + k] * c[k];
      d %= M; if (d < 0) d += M;
      cnt[((long long)r * (J + 1) + j) * M + d]++;
    }
    return;
  }
  /* remaining coordinates k..t-1: y_i = c_i + i/t; their sum is T */
  double T = -(double)S;
  for (int i = k; i < t; i++) T += (double)i / t;
  double m = t - k - 1;
  double A = (m + 1) / m, B = -2 * T / m, C = T * T / m - (R2 - Q);
  double disc = B * B - 4 * A * C;
  if (disc < 0) return;
  double sd = sqrt(disc);
  double ylo = (-B - sd) / (2 * A), yhi = (-B + sd) / (2 * A);
  long long lo = (long long)ceil(ylo - (double)k / t - 1e-6);
  long long hi = (long long)floor(yhi - (double)k / t + 1e-6);
  for (long long v = lo; v <= hi; v++) {
    c[k] = v;
    for (int r = 0; r < K; r++) dot[k + 1][r] = dot[k][r] + a[r * t + k] * v;
    double y = v + (double)k / t;
    rec(k + 1, S + v, Q + y * y);
  }
}

int main(void) {
  if (scanf("%d %d %d", &t, &n, &K) != 3) return 1;
  M = t * t; J = n / t;
  a = malloc(sizeof(long long) * K * t);
  for (int i = 0; i < K * t; i++) scanf("%lld", &a[i]);
  cnt = calloc((size_t)K * (J + 1) * M, sizeof(long long));
  double s = 0; for (int r = 0; r < t; r++) s += (double)r * r;
  R2 = (2.0 / t) * (n + s / (2.0 * t)) + 1e-6;
  for (int r = 0; r < K; r++) dot[0][r] = 0;
  rec(0, 0, 0.0);
  fprintf(stderr, "cores size<=n: %lld, used (size==n mod t): %lld\n", ncores_all, ncores_used);
  for (int r = 0; r < K; r++)
    for (int j = 0; j <= J; j++) {
      for (int w = 0; w < M; w++) printf("%lld ", cnt[((long long)r * (J + 1) + j) * M + w]);
      printf("\n");
    }
  return 0;
}
