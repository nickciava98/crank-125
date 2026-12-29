/* Writes, for every partition of n, its 15 base statistics mod 125 (one byte each), in the order of p15g.c:
   S = (crank, l, lambda1, durfee, omega, distinct, BG, odd, n(lambda), sum lambda^2, Q0..Q4) with Q = the five
   statistics of the chosen kind: m (quotient sizes), lq (numbers of parts of the quotient components),
   core (charges c0..c3 of the 5-core and its number of parts).
   usage: p15dump n kind out.bin                                                                              */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define NS 15
static int n, lam[200], LQ = 0, CORE = 0; static FILE *fo; static long long cnt = 0;
static uint8_t buf[1 << 20]; static int bl = 0;
static int md(long v){ v %= 125; if (v < 0) v += 125; return (int)v; }
static void leaf(int l){
  int S0[NS]; int l1 = lam[0];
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
    int pos[200], np = 0;
    for (int r = 0; r < 5; r++) for (int j = 0; j < c5[r]; j++) pos[np++] = r + 5*j;
    for (int i = 0; i < np; i++) for (int k = i+1; k < np; k++) if (pos[k] > pos[i]){ int t = pos[i]; pos[i] = pos[k]; pos[k] = t; }
    int lk = 0; for (int i = 0; i < np; i++) if (pos[i] - (B - 1 - i) > 0) lk++;
    for (int r = 0; r < 4; r++) S0[10+r] = md(c5[r] - B/5);
    S0[14] = md(lk);
  }
  for (int k = 0; k < NS; k++) buf[bl++] = (uint8_t)S0[k];
  if (bl > (int)sizeof(buf) - NS){ fwrite(buf, 1, bl, fo); bl = 0; }
  cnt++;
}
static void rec(int rem, int maxp, int l){
  if (rem == 0){ leaf(l); return; }
  int m = rem < maxp ? rem : maxp;
  for (int p = m; p >= 1; p--){ lam[l] = p; rec(rem-p, p, l+1); }
}
int main(int argc, char **argv){
  if (argc < 4){ fprintf(stderr, "usage: p15dump n kind out.bin\n"); return 1; }
  n = atoi(argv[1]); LQ = argv[2][0] == 'l'; CORE = argv[2][0] == 'c';
  fo = fopen(argv[3], "wb");
  for (int l1 = n; l1 >= 1; l1--){ lam[0] = l1; rec(n-l1, l1, 1); }
  fwrite(buf, 1, bl, fo); fclose(fo);
  fprintf(stderr, "n=%d kind=%s: %lld partitions written\n", n, argv[2], cnt);
  return 0;
}
