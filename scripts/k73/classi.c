/* Classi n mod L dove m divide p(n), F(n+1) e lo scarto c(n) = F(n+1) - p(n), per ogni n <= N della classe.
   p(n) mod m con la ricorrenza pentagonale di Eulero, F(n+1) mod m con la ricorrenza. uso: classi m L N */
#include <stdio.h>
#include <stdlib.h>
int main(int c, char **v) {
  long m = atol(v[1]), L = atol(v[2]), N = atol(v[3]);
  long *p = malloc((N + 1) * sizeof(long)), *F = malloc((N + 2) * sizeof(long));
  p[0] = 1 % m;
  for (long n = 1; n <= N; n++) {
    long s = 0;
    for (long k = 1;; k++) {
      long g1 = k * (3 * k - 1) / 2, g2 = k * (3 * k + 1) / 2;
      if (g1 > n) break;
      long sg = (k & 1) ? 1 : -1;
      s += sg * p[n - g1];
      if (g2 <= n) s += sg * p[n - g2];
      s %= m;
    }
    p[n] = ((s % m) + m) % m;
  }
  F[0] = 0; F[1] = 1 % m;
  for (long i = 2; i <= N + 1; i++) F[i] = (F[i - 1] + F[i - 2]) % m;
  long alpha = 0;
  for (long i = 1; i <= N + 1; i++) if (F[i] == 0) { alpha = i; break; }
  char *aP = malloc(L), *aF = malloc(L), *aC = malloc(L); long *wit = malloc(L * sizeof(long)), *cnt = calloc(L, sizeof(long));
  for (long r = 0; r < L; r++) { aP[r] = aF[r] = aC[r] = 1; wit[r] = -1; }
  for (long n = 0; n <= N; n++) {
    long r = n % L; cnt[r]++;
    if (p[n]) aP[r] = 0;
    if (F[n + 1]) aF[r] = 0;
    if ((F[n + 1] - p[n]) % m) { if (aC[r]) wit[r] = n; aC[r] = 0; }
  }
  long nP = 0, nF = 0, nC = 0, mincnt = N;
  for (long r = 0; r < L; r++) { nP += aP[r]; nF += aF[r]; nC += aC[r]; if (cnt[r] < mincnt) mincnt = cnt[r]; }
  printf("m=%ld L=%ld N=%ld alpha(m)=%ld min n per classe=%ld\n", m, L, N, alpha, mincnt);
  printf("classi con m|p: %ld  con m|F(n+1): %ld  con m|c: %ld\n", nP, nF, nC);
  long shown = 0;
  for (long r = 0; r < L && shown < 40; r++) if (aC[r]) { printf("  m|c su n = %ld mod %ld (p:%d F:%d)\n", r, L, aP[r], aF[r]); shown++; }
  shown = 0;
  for (long r = 0; r < L && shown < 10; r++) if (aP[r]) { printf("  m|p su n = %ld mod %ld\n", r, L); shown++; }
  long maxw = 0; for (long r = 0; r < L; r++) if (!aC[r] && wit[r] > maxw) maxw = wit[r];
  printf("testimone piu' grande di m non| c: n = %ld\n", maxw);
  return 0;
}
