/* k47 (giro 52): Teorema Sigma per t = 7 sul crank di Garvan mod 49 (Garvan 2001, Cor. 3.1; ctk.garvan49).
   Per n = 49k+47: chiave (cella, hash a 58 bit del 7-quoziente); confronta i multinsiemi fra le celle con lo stesso c2.
   Uso: sigma7 n cap                                                                                       */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define T 7
static int n, lam[400]; static unsigned long long *KEY; static long long NK = 0, ct[49];
static int fdiv(int a, int b){ int q = a / b; if ((a % b != 0) && ((a < 0) != (b < 0))) q--; return q; }
static int pmod(int a, int m){ int r = a % m; return r < 0 ? r + m : r; }
static int gc3(const int *mu, int L){
  long S = 0; int d[T] = {0}; int dummy[T];
  for (int j = 1; j <= L; j++){ int x = mu[j-1] - j; S += (long)x * fdiv(x, T); d[pmod(x, T)]++; }
  for (int k = 1; k <= T; k++){ int x = -L - k; dummy[pmod(x, T)] = fdiv(x, T); }
  long C = 0; for (int i = 1; i < T; i++) C += (long)i * ((long)d[i] * (d[i] + 1) / 2 + (long)d[i] * dummy[i]);
  return pmod((int)((S - C) % T), T);
}
static void leaf(int l){
  int r[T] = {0};
  for (int i = 0; i < l; i++){ int base = pmod(1 - (i + 1), T); int full = lam[i] / T, rem = lam[i] % T;
    for (int k = 0; k < T; k++) r[k] += full; for (int k = 0; k < rem; k++) r[(base + k) % T]++; }
  int c1 = pmod(5*r[1] - r[2] - r[3] + r[4] + r[5] - 5*r[6], T);
  long s = r[0]; for (int i = 0; i < T; i++) s -= (long)r[i]*r[i] - (long)r[i]*r[(i+1)%T];
  int c2 = (pmod((int)(s % T), T) == 0) ? pmod(r[3] + 4*r[4] - 4*r[5] - r[6], T) : gc3(lam, l);
  int cell = c1 * T + c2;
  int B = l + ((T - l % T) % T); if (B == 0) B = T;
  int lev[T][80]; int nb[T] = {0};
  for (int i = 0; i < B; i++){ int Li = (i < l) ? lam[i] : 0; int beta = Li + (B - 1 - i); lev[beta % T][nb[beta % T]++] = beta / T; }
  unsigned long long h = 1469598103934665603ULL;
  for (int rr = 0; rr < T; rr++){
    for (int a = 1; a < nb[rr]; a++){ int v = lev[rr][a], b = a - 1; while (b >= 0 && lev[rr][b] < v){ lev[rr][b+1] = lev[rr][b]; b--; } lev[rr][b+1] = v; }
    h = (h ^ (0x100 + rr)) * 1099511628211ULL;
    for (int j = 0; j < nb[rr]; j++){ int p = lev[rr][j] - (nb[rr] - 1 - j); if (p > 0) h = (h ^ (unsigned)p) * 1099511628211ULL; }
  }
  KEY[NK++] = ((unsigned long long)cell << 58) | (h & ((1ULL << 58) - 1)); ct[cell]++;
}
static void rec(int rem, int maxp, int l){ if (rem == 0){ leaf(l); return; } int m = rem < maxp ? rem : maxp; for (int p = m; p >= 1; p--){ lam[l] = p; rec(rem - p, p, l + 1); } }
static int cmpu(const void *a, const void *b){ unsigned long long x = *(const unsigned long long *)a, y = *(const unsigned long long *)b; return x < y ? -1 : x > y; }
int main(int argc, char **argv){
  n = atoi(argv[1]); KEY = malloc(atoll(argv[2]) * 8);
  for (int l1 = n; l1 >= 1; l1--){ lam[0] = l1; rec(n - l1, l1, 1); }
  qsort(KEY, NK, 8, cmpu);
  long long start[50]; int c = 0; start[0] = 0;
  for (long long i = 0; i < NK; i++) while ((int)(KEY[i] >> 58) > c){ c++; start[c] = i; }
  while (c < 49){ c++; start[c] = NK; }
  int allsame = 1, eqsize = 1;
  for (int C = 1; C < 49; C++) if (ct[C] != ct[0]) eqsize = 0;
  for (int j = 0; j < T; j++) for (int a = 1; a < T; a++){
    int C0 = j, C1 = a * T + j; long long L0 = start[C0+1] - start[C0], L1 = start[C1+1] - start[C1];
    int same = (L0 == L1);
    for (long long t = 0; same && t < L0; t++) if ((KEY[start[C0] + t] << 6) != (KEY[start[C1] + t] << 6)) same = 0;
    if (!same) allsame = 0;
  }
  printf("t=7 n=%d p(n)=%lld celle uguali (%lld): %s; quozienti per cella dipendono solo da c2: %s\n", n, NK, ct[0], eqsize ? "si" : "NO", allsame ? "SI" : "NO");
  return 0;
}
