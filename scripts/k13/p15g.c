/* Row 3 at the mandate's minimum: 15 base statistics on P_n,
   S = (crank, l, lambda1, durfee, omega, distinct, BG, odd, n(lambda), sum lambda^2, m0..m4)
   with m_r the sizes of the 5-quotient components (abacus with 5*ceil(l/5) beads, runner = beta mod 5).
   One pass tests, at level M in {5, 25, 125}, every lift a = L + (M/5) b, b = (c, b3..b14) in F_5^15 with the
   first three coordinates c fixed by the command line:
       T(b) = sum_{lambda |- n} g^{(125/M) (L.S) + 25 b.S}   in F_P,  g of order 125.
   The sum over b3..b14 is a 12-dimensional DFT of size 5 of the weighted law of (S3..S14 mod 5).
   T(b) != 0 proves that L + (M/5) b is not equidistributed mod M on P_n (evaluation principle).
   usage: p15g n P g M L0,..,L14 c0,c1,c2 zeros.txt kind perm
   kind = m (quotient sizes), lq (numbers of parts of the quotient components) or
   core (charges c0..c3 of the 5-core and its number of parts l(kappa));
   perm = 15 indices: the statistics in the order used (first three = the chunk coordinates); L and the
   output are in the permuted order.                                                    */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define NS 15
#define PC 1073740501ULL   /* the prime of the runs, as a constant: 5 products < 5*2^60 < 2^64 */
#define D 12
static int n, lam[200], M, L[NS], C3[3], LQ = 0, CORE = 0, PERM[NS];
static uint64_t P, gp[125], g5p[5];
static uint32_t *H; static long long cnt = 0;
static int md(long v){ v %= 125; if (v < 0) v += 125; return (int)v; }
static void leaf(int l){
  int S0[NS], S[NS]; int l1 = lam[0];
  int om = 0; for (int i = l-1; i >= 0 && lam[i] == 1; i--) om++;
  if (om == 0) S0[0] = md(l1); else { int mu = 0; for (int i = 0; i < l; i++) if (lam[i] > om) mu++; S0[0] = md(mu-om); }
  S0[1] = md(l); S0[2] = md(l1);
  int d = 0; while (d < l && lam[d] >= d+1) d++; S0[3] = md(d);
  S0[4] = md(om);
  int dist = 1; for (int i = 1; i < l; i++) if (lam[i] != lam[i-1]) dist++; S0[5] = md(dist);
  long bg = 0, odd = 0, nl = 0, sq = 0;
  for (int i = 0; i < l; i++){ if (lam[i] & 1){ odd++; bg += (i%2 == 0) ? 1 : -1; } nl += (long)i*lam[i]; sq += (long)lam[i]*lam[i]; }
  S0[6] = md(bg); S0[7] = md(odd); S0[8] = md(nl); S0[9] = md(sq);
  int B = ((l+4)/5)*5; if (B == 0) B = 5;
  int c5[5] = {0,0,0,0,0}; long q[5] = {0,0,0,0,0}, lq[5] = {0,0,0,0,0};
  for (int i = B; i >= 1; i--){ int li = (i <= l) ? lam[i-1] : 0; int beta = li - i + B; int r = beta%5, lev = beta/5;
    q[r] += lev - c5[r]; if (lev - c5[r] > 0) lq[r]++; c5[r]++; }
  for (int r = 0; r < 5; r++) S0[10+r] = md(LQ ? lq[r] : q[r]);
  if (CORE){
    int pos[200], np = 0;                      /* beads of the 5-core, pushed down on each runner */
    for (int r = 0; r < 5; r++) for (int j = 0; j < c5[r]; j++) pos[np++] = r + 5*j;
    for (int i = 0; i < np; i++) for (int k = i+1; k < np; k++) if (pos[k] > pos[i]){ int t = pos[i]; pos[i] = pos[k]; pos[k] = t; }
    int lk = 0; for (int i = 0; i < np; i++) if (pos[i] - (B - 1 - i) > 0) lk++;
    for (int r = 0; r < 4; r++) S0[10+r] = md(c5[r] - B/5);
    S0[14] = md(lk);
  }
  for (int k = 0; k < NS; k++) S[k] = S0[PERM[k]];
  long e = 0; for (int k = 0; k < NS; k++) e += (long)L[k]*S[k];
  e = (125/M) * (e % M) + 25 * ((long)C3[0]*S[0] + (long)C3[1]*S[1] + (long)C3[2]*S[2]);
  e %= 125;
  long idx = 0; for (int k = NS-1; k >= 3; k--) idx = idx*5 + S[k]%5;
  uint64_t v = H[idx] + gp[e]; if (v >= P) v -= P; H[idx] = (uint32_t)v; cnt++;
}
static void rec(int rem, int maxp, int l){
  if (rem == 0){ leaf(l); return; }
  int m = rem < maxp ? rem : maxp;
  for (int p = m; p >= 1; p--){ lam[l] = p; rec(rem-p, p, l+1); }
}
int main(int argc, char **argv){
  if (argc < 10){ fprintf(stderr, "usage\n"); return 1; }
  n = atoi(argv[1]); P = strtoull(argv[2], 0, 10); uint64_t g = strtoull(argv[3], 0, 10); M = atoi(argv[4]);
  sscanf(argv[5], "%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d", &L[0],&L[1],&L[2],&L[3],&L[4],&L[5],&L[6],&L[7],&L[8],&L[9],&L[10],&L[11],&L[12],&L[13],&L[14]);
  sscanf(argv[6], "%d,%d,%d", &C3[0], &C3[1], &C3[2]);
  LQ = argv[8][0] == 'l'; CORE = argv[8][0] == 'c';
  { char *t = argv[9]; for (int k = 0; k < NS; k++){ PERM[k] = (int)strtol(t, &t, 10); if (*t == ',') t++; } }
  gp[0] = 1; for (int i = 1; i < 125; i++) gp[i] = gp[i-1]*g % P;
  if (P != PC || gp[124]*g % P != 1 || gp[25] == 1){ fprintf(stderr, "g has not order 125\n"); return 1; }
  for (int i = 0; i < 5; i++) g5p[i] = gp[25*i];
  long N = 1; for (int k = 0; k < D; k++) N *= 5;
  H = calloc(N, sizeof(uint32_t)); if (!H){ fprintf(stderr, "no memory\n"); return 1; }
  for (int l1 = n; l1 >= 1; l1--){ lam[0] = l1; rec(n-l1, l1, 1); }
  fprintf(stderr, "n=%d: %lld partitions\n", n, cnt);
  long st = 1;
  for (int ax = 0; ax < D; ax++, st *= 5){
    for (long hi = 0; hi < N; hi += 5*st) for (long lo = 0; lo < st; lo++){
      long b = hi + lo; uint64_t v[5], o[5];
      for (int x = 0; x < 5; x++) v[x] = H[b + x*st];
      for (int k = 0; k < 5; k++){ uint64_t s = 0; for (int x = 0; x < 5; x++) s += v[x]*g5p[(k*x)%5]; o[k] = s % PC; }
      for (int k = 0; k < 5; k++) H[b + k*st] = (uint32_t)o[k];
    }
  }
  FILE *f = fopen(argv[7], "w"); long z = 0;
  for (long i = 0; i < N; i++) if (H[i] == 0){
    z++; if (z <= 2000000){ long t = i; fprintf(f, "%d,%d,%d", C3[0], C3[1], C3[2]);
      for (int k = 0; k < D; k++){ fprintf(f, ",%ld", t%5); t /= 5; } fprintf(f, "\n"); } }
  fclose(f);
  printf("n=%d M=%d c=%d,%d,%d zeros=%ld T0=%u\n", n, M, C3[0], C3[1], C3[2], z, H[0]);
  return 0;
}
