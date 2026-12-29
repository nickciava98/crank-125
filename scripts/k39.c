/* Riga 14: certificato mod 5 condizionato nelle celle di Garvan, per enumerazione esatta.
   Enumera le partizioni di n (25n'+24), per ciascuna calcola:
     - la cella di Garvan garvan25 in {0..24}  (c1*5 + c2, via rvec/garvan_s/garvan_c3)
     - il vettore (c1..c4, m0..m4) mod 5  [cariche abaco del 5-core, taglie del 5-quoziente]
   Accumula H[cella*5^9 + idx], idx base-5 di (c1,c2,c3,c4,m0,m1,m2,m3,m4).
   Uso: k39 n out.bin                                                      */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static int n, lam[260];
static uint32_t *H;
static long long cnt = 0;
#define POW9 1953125L   /* 5^9 */
static int fdiv(int a, int b){ int q = a / b; if ((a % b != 0) && ((a < 0) != (b < 0))) q--; return q; }
static int pmod(int a, int m){ int r = a % m; if (r < 0) r += m; return r; }

static void leaf(int l){
  /* rvec r[0..4]: numero di celle (i,j) con (j-i) mod 5 == k */
  int r[5] = {0,0,0,0,0};
  for (int i = 0; i < l; i++){
    int pi = lam[i];
    /* celle (i+1, j), j=1..pi ; (j-(i+1)) mod 5 */
    int base = pmod(1 - (i+1), 5);         /* (j-i) for j=1 */
    /* conteggio per residuo: pi celle a partire da residuo base, ciclico */
    int full = pi / 5, rem = pi % 5;
    for (int k = 0; k < 5; k++) r[k] += full;
    for (int k = 0; k < rem; k++) r[(base + k) % 5]++;
  }
  int c1g = pmod(2*r[1] - r[2] + r[3] - 2*r[4], 5);
  /* garvan_s(r) = r0 - sum_i (r_i^2 - r_i r_{i+1}) */
  int gs = r[0];
  for (int i = 0; i < 5; i++) gs -= r[i]*r[i] - r[i]*r[(i+1)%5];
  int c2g;
  if (pmod(gs,5) == 0){
    c2g = pmod(r[2] - r[3], 5);
  } else {
    /* garvan_c3: T = sum_j (lam_j - j) floor((lam_j - j)/5); seq over j=1..l */
    long T = 0; int d[5] = {0,0,0,0,0};
    for (int j = 1; j <= l; j++){ int x = lam[j-1] - j; T += (long)x * fdiv(x,5); d[pmod(x,5)]++; }
    /* dummy[res] = floor((-l-k)/5) for the k in 1..5 with (-l-k)%5==res */
    int dummy[5]; for (int k = 1; k <= 5; k++){ int x = -l-k; dummy[pmod(x,5)] = fdiv(x,5); }
    long C = 0; for (int i = 1; i < 5; i++) C += (long)i * ( (long)d[i]*(d[i]+1)/2 + (long)d[i]*dummy[i] );
    c2g = (int)pmod((int)((T - C) % 5), 5);
  }
  int cell = c1g*5 + c2g;

  /* abaco 5-core: B = 5*ceil(l/5) (B=5 se l==0); beta_i = lam_i - i + B, i=1..B */
  int B = ((l + 4)/5)*5; if (B == 0) B = 5;
  int cnt5[5] = {0,0,0,0,0}; long q[5] = {0,0,0,0,0};
  for (int i = B; i >= 1; i--){
    int li = (i <= l) ? lam[i-1] : 0;
    int beta = li - i + B;                 /* >= 0 */
    int rr = beta % 5, lev = beta / 5;
    q[rr] += lev - cnt5[rr]; cnt5[rr]++;
  }
  int cch[5], msz[5];
  for (int k = 0; k < 5; k++){ cch[k] = pmod(cnt5[k] - B/5, 5); msz[k] = pmod((int)(q[k] % 5), 5); }

  long idx = 0;
  idx = idx*5 + cch[1]; idx = idx*5 + cch[2]; idx = idx*5 + cch[3]; idx = idx*5 + cch[4];
  idx = idx*5 + msz[0]; idx = idx*5 + msz[1]; idx = idx*5 + msz[2]; idx = idx*5 + msz[3]; idx = idx*5 + msz[4];
  H[(long)cell*POW9 + idx]++; cnt++;
}
static void rec(int rem, int maxp, int l){
  if (rem == 0){ leaf(l); return; }
  int m = rem < maxp ? rem : maxp;
  for (int p = m; p >= 1; p--){ lam[l] = p; rec(rem-p, p, l+1); }
}
int main(int argc, char**argv){
  n = atoi(argv[1]); char*out = argv[2];
  long sz = 25L*POW9;
  H = calloc(sz, sizeof(uint32_t));
  if (!H){ fprintf(stderr,"calloc fail\n"); return 1; }
  for (int l1 = n; l1 >= 1; l1--){ lam[0] = l1; rec(n-l1, l1, 1); }
  FILE*f = fopen(out,"wb"); fwrite(H, sizeof(uint32_t), sz, f); fclose(f);
  fprintf(stderr, "done %lld partitions (n=%d)\n", cnt, n);
  return 0;
}
