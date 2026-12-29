/* k46 (riga 14, giro 52): feasibility ESATTA del 5-coloring bilanciato dentro le celle di Garvan
   per la classe «qualunque funzione g: (Z/5)^k -> Z/5 di k delle 10 statistiche-base di
   profondita' 2» (rank(Q^j) mod 5, gc3(Q^j), j=0..4), k = 1, 2, 3.
   Input: marginali di k46_marg (marg_<n>.bin). DFS come k41.c (pruning di raggiungibilita',
   symmetry breaking sui colori), cap di nodi -> UNDECIDED (passa all'ILP k46_ilp.py).
   Uso: k46_feas marg.bin k                                                             */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static long long tot[25], S1[10][25][5], S2[45][25][25], S3[120][25][125];
static int NY; static long long q;
static long long M[25][125], colsum[25][5], suf[25][126];
static int order[125]; static long long nodes, CAP = 2000000000LL;

static int reachable(int t){
  for (int C = 0; C < 25; C++) for (int v = 0; v < 5; v++)
    if (q - colsum[C][v] > suf[C][t]) return 0;
  return 1;
}
static int dfs(int t, int nc){
  if (++nodes > CAP) return -1;
  if (t == NY){
    for (int C = 0; C < 25; C++) for (int v = 0; v < 5; v++) if (colsum[C][v] != q) return 0;
    return 1;
  }
  if (NY - t < 5 - nc) return 0;
  int y = order[t], vmax = nc < 5 ? nc : 4;
  for (int v = 0; v <= vmax; v++){
    int ok = 1;
    for (int C = 0; C < 25; C++) if (colsum[C][v] + M[C][y] > q){ ok = 0; break; }
    if (!ok) continue;
    for (int C = 0; C < 25; C++) colsum[C][v] += M[C][y];
    int r = reachable(t+1) ? dfs(t+1, v == nc ? nc+1 : nc) : 0;
    for (int C = 0; C < 25; C++) colsum[C][v] -= M[C][y];
    if (r) return r;
  }
  return 0;
}
static double var(int y){
  double m = 0, s = 0; for (int C = 0; C < 25; C++) m += M[C][y]; m /= 25;
  for (int C = 0; C < 25; C++) s += (M[C][y]-m)*(M[C][y]-m); return s;
}
static const char *lab[10] = {"r0","r1","r2","r3","r4","g0","g1","g2","g3","g4"};
int main(int argc, char **argv){
  FILE *f = fopen(argv[1], "rb"); int k = atoi(argv[2]);
  if (fread(tot,sizeof tot,1,f)!=1 || fread(S1,sizeof S1,1,f)!=1 || fread(S2,sizeof S2,1,f)!=1 || fread(S3,sizeof S3,1,f)!=1){ puts("read error"); return 2; }
  fclose(f);
  NY = k==1 ? 5 : k==2 ? 25 : 125;
  for (int C = 1; C < 25; C++) if (tot[C] != tot[0]){ puts("celle diseguali"); return 2; }
  if (tot[0] % 5){ puts("|C| non divisibile per 5"); return 2; }
  q = tot[0] / 5;
  int idx[120][3], ns = 0;
  if (k==1) for (int i=0;i<10;i++){ idx[ns][0]=i; ns++; }
  if (k==2) for (int i=0;i<10;i++) for (int j=i+1;j<10;j++){ idx[ns][0]=i; idx[ns][1]=j; ns++; }
  if (k==3) for (int i=0;i<10;i++) for (int j=i+1;j<10;j++) for (int l=j+1;l<10;l++){ idx[ns][0]=i; idx[ns][1]=j; idx[ns][2]=l; ns++; }
  printf("k=%d |C|=%lld q=%lld sottoinsiemi=%d\n", k, tot[0], q, ns);
  int inf = 0, feas = 0, und = 0;
  for (int s = 0; s < ns; s++){
    for (int C = 0; C < 25; C++) for (int y = 0; y < NY; y++)
      M[C][y] = k==1 ? S1[s][C][y] : k==2 ? S2[s][C][y] : S3[s][C][y];
    for (int i = 0; i < NY; i++) order[i] = i;
    for (int i = 0; i < NY; i++) for (int j = i+1; j < NY; j++)
      if (var(order[j]) > var(order[i])){ int t = order[i]; order[i] = order[j]; order[j] = t; }
    for (int C = 0; C < 25; C++){ suf[C][NY] = 0; for (int t = NY-1; t >= 0; t--) suf[C][t] = suf[C][t+1] + M[C][order[t]]; }
    memset(colsum, 0, sizeof colsum); nodes = 0;
    int r = dfs(0, 0);
    char nm[32] = ""; for (int i = 0; i < k; i++){ strcat(nm, lab[idx[s][i]]); if (i < k-1) strcat(nm, ","); }
    if (r == 1){ printf("(%s) *** FEASIBLE ***\n", nm); feas++; }
    else if (r == -1){ printf("(%s) UNDECIDED %lld\n", nm, nodes); und++; }
    else { printf("(%s) infeasible %lld\n", nm, nodes); inf++; }
    fflush(stdout);
  }
  printf("TOT k=%d: infeasible=%d FEASIBLE=%d UNDECIDED=%d\n", k, inf, feas, und);
  return 0;
}
