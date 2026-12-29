/* Riga 14/2/10: feasibility ESATTA del 5-coloring within-cell per la classe
   "qualunque funzione g di k delle 9 coordinate di carica di profondita' 1".
   H[25][5^9] da k39 (enum esatta). Per ogni sottoinsieme di k coordinate: marginale
   M[25][5^k], poi DFS esaustivo (upper-bound pruning + symmetry breaking sui colori).
   "infeasible" su tutti i sottoinsiemi = DIMOSTRAZIONE che nessuna g di quella classe
   e' within-cell equidistribuita.  Uso: k41 H.bin k                                   */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define POW9 1953125L
static uint32_t *H;        /* 25 * POW9 */
static uint8_t  *dig;      /* POW9 * 9 : cifre base-5, dig[x*9+p] */
static int k, NY;
static long long q;        /* target per cella per colore = |C|/5 */
static long long *M;       /* 25 * NY */
static long long colsum[25][5];
static int order[640];     /* NY<=625 per k<=4 */
static long long nodes, CAP = 4000000000LL;
static int gassign[640];
static long long suf[25][641];   /* suf[C][t] = peso residuo in cella C dalle posizioni >= t */

/* raggiungibilita': ogni colore v deve poter ancora arrivare a q in ogni cella col residuo */
static int reachable(int t){
  for (int C = 0; C < 25; C++){
    long long rem = suf[C][t];
    for (int v = 0; v < 5; v++)
      if (q - colsum[C][v] > rem) return 0;   /* deficit > peso disponibile: impossibile */
  }
  return 1;
}

static int dfs(int t, int ncolors){
  if (++nodes > CAP) return -1;                 /* -1 = timeout */
  if (t == NY){
    for (int C = 0; C < 25; C++)
      for (int v = 0; v < 5; v++)
        if (colsum[C][v] != q) return 0;
    return 1;
  }
  /* se restano meno item che colori ancora da introdurre, impossibile completare a 5 */
  if ((NY - t) < (5 - ncolors)) return 0;
  int y = order[t];
  int vmax = ncolors < 5 ? ncolors : 4;         /* symmetry breaking: nuovo colore solo il prossimo */
  for (int v = 0; v <= vmax; v++){
    int ok = 1;
    for (int C = 0; C < 25; C++){
      if (colsum[C][v] + M[C*NY + y] > q){ ok = 0; break; }
    }
    if (!ok) continue;
    for (int C = 0; C < 25; C++) colsum[C][v] += M[C*NY + y];
    gassign[y] = v;
    int nc = (v == ncolors) ? ncolors + 1 : ncolors;
    int r = -2;
    if (reachable(t+1)) r = dfs(t+1, nc);       /* -2 = potato, continua */
    else r = 0;
    for (int C = 0; C < 25; C++) colsum[C][v] -= M[C*NY + y];
    if (r == 1 || r == -1) return r;
  }
  return 0;
}

static double varcell(int y){
  double mean = 0; for (int C = 0; C < 25; C++) mean += M[C*NY+y]; mean /= 25.0;
  double v = 0; for (int C = 0; C < 25; C++){ double d = M[C*NY+y]-mean; v += d*d; }
  return v;
}

int main(int argc, char**argv){
  char*path = argv[1]; k = atoi(argv[2]);
  NY = 1; for (int i = 0; i < k; i++) NY *= 5;
  H = malloc(25L*POW9*sizeof(uint32_t));
  FILE*f = fopen(path,"rb"); fread(H, sizeof(uint32_t), 25L*POW9, f); fclose(f);
  long long cell = 0; for (long x = 0; x < POW9; x++) cell += H[x];
  q = cell / 5;
  if (cell % 5){ printf("|C| non divisibile per 5\n"); return 1; }
  dig = malloc(POW9*9);
  for (long x = 0; x < POW9; x++){ long t = x; for (int p = 8; p >= 0; p--){ dig[x*9+p] = t%5; t/=5; } }
  M = malloc(25L*NY*sizeof(long long));

  int coords[9]; int cnt_comb = 0, feasible_any = 0, undec = 0;
  printf("k=%d: |C|=%lld q=%lld NY=5^%d=%d\n", k, cell, q, k, NY);
  /* enumera combinazioni di k indici fra 0..8 */
  for (int mask = 0; mask < 512; mask++){
    if (__builtin_popcount(mask) != k) continue;
    int nc = 0; for (int p = 0; p < 9; p++) if (mask&(1<<p)) coords[nc++] = p;
    memset(M, 0, 25L*NY*sizeof(long long));
    for (long x = 0; x < POW9; x++){
      int key = 0; for (int i = 0; i < k; i++) key = key*5 + dig[x*9 + coords[i]];
      for (int C = 0; C < 25; C++) M[C*NY + key] += H[C*POW9 + x];
    }
    /* order per varianza decrescente */
    for (int i = 0; i < NY; i++) order[i] = i;
    for (int i = 0; i < NY; i++) for (int j2 = i+1; j2 < NY; j2++)
      if (varcell(order[j2]) > varcell(order[i])){ int tmp=order[i]; order[i]=order[j2]; order[j2]=tmp; }
    for (int C = 0; C < 25; C++){
      suf[C][NY] = 0;
      for (int t = NY-1; t >= 0; t--) suf[C][t] = suf[C][t+1] + M[C*NY + order[t]];
    }
    memset(colsum, 0, sizeof(colsum));
    nodes = 0;
    int r = dfs(0, 0);
    static const char*lab[9] = {"c1","c2","c3","c4","m0","m1","m2","m3","m4"};
    char name[64]; name[0]=0; for (int i=0;i<k;i++){ strcat(name, lab[coords[i]]); if(i<k-1) strcat(name,","); }
    if (r == -1){ printf("(%s) UNDECIDED (cap nodi, %lld)\n", name, nodes); undec++; }
    else if (r == 1){ printf("(%s) *** FEASIBLE *** (%lld nodi)\n", name, nodes); feasible_any++; }
    else printf("(%s) infeasible (%lld nodi)\n", name, nodes);
    cnt_comb++;
  }
  printf("\ntestati %d sottoinsiemi. feasible=%d undecided=%d\n", cnt_comb, feasible_any, undec);
  if (feasible_any) printf("ATTENZIONE: candidata terza coordinata trovata, verificare\n");
  else if (undec)   printf("PARZIALE: %d non conclusi (cap)\n", undec);
  else printf("ESAURITO: nessuna funzione di %d coordinate di profondita' 1 e' within-cell equidistribuita (esatto, n=74)\n", k);
  return 0;
}
