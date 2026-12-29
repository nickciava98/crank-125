// k74 prototipo: prefiltro sui conteggi di W_124 mod 2^64 (nessuna parola ordinata), automi a S stati letti da sinistra.
// Per ogni (delta, c) casuale: conteggi per stato finale e residuo; per ogni f (f_0 = 0) il test
// (x_f[j] - x_f[0]) mod 2^64 in [-B, B] per j = 1..4, B = p(124). Conta i (delta,c,f) che passano.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>
#define N 124
static const uint64_t B = 2841940500ULL;
static uint64_t rng=88172645463325252ULL; static uint64_t xr(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
int main(int argc,char**argv){
  int S=atoi(argv[1]); long T=atol(argv[2]);
  long pass=0, passdc=0; clock_t t0=clock();
  for(long it=0;it<T;it++){
    int d[8][2], a[8][2];
    int reach;
    do{ for(int q=0;q<S;q++)for(int l=0;l<2;l++){d[q][l]=xr()%S;a[q][l]=xr()%5;}
        int R[8]={1,0,0,0,0,0,0,0}; for(int it2=0;it2<S;it2++)for(int q=0;q<S;q++)if(R[q]){R[d[q][0]]=1;R[d[q][1]]=1;}
        reach=1; for(int q=0;q<S;q++)if(!R[q])reach=0; } while(!reach);
    static uint64_t u[N+1][8][5];
    for(int n=0;n<=N;n++)for(int q=0;q<S;q++)for(int j=0;j<5;j++)u[n][q][j]=0;
    u[0][0][0]=1;
    for(int n=1;n<=N;n++)for(int q=0;q<S;q++)for(int l=0;l<2;l++){int m=n-(l+1); if(m<0)continue;
      int p=d[q][l], r=a[q][l]; for(int j=0;j<5;j++) u[n][p][(j+r)%5]+=u[m][q][j];}
    // f-loop a somme parziali sulla sola differenza j=1 (poi j=2..4 solo se passa)
    long np=0; uint64_t G[8][5][5];
    for(int q=0;q<S;q++)for(int k=0;k<5;k++)for(int j=0;j<5;j++)G[q][j][k]=u[N][q][((j-k)%5+5)%5]-u[N][q][((-k)%5+5)%5];
    int f[8]={0};
    // ricorsione iterativa: odometro con somme parziali per j=1
    uint64_t ps[9]; ps[0]=G[0][1][0];
    int depth=1; f[1]=-1;
    while(depth>0){
      if(depth==S){ uint64_t dd=ps[S-1];
        if(dd<=B || dd>=(uint64_t)0-B){ int ok=1; for(int j=2;j<5;j++){uint64_t t=0; for(int q=0;q<S;q++)t+=G[q][j][f[q]]; if(!(t<=B||t>=(uint64_t)0-B)){ok=0;break;}} if(ok)np++; }
        depth--; continue; }
      f[depth]++; if(f[depth]>4){ depth--; continue; }
      ps[depth]=ps[depth-1]+G[depth][1][f[depth]];
      depth++; if(depth<S) f[depth]=-1;
    }
    pass+=np; if(np)passdc++;
  }
  double sec=(double)(clock()-t0)/CLOCKS_PER_SEC;
  printf("[tutti raggiungibili] S=%d prove=%ld (delta,c,f) che passano=%ld, (delta,c) con almeno un f=%ld, %.2f us per (delta,c)\n",S,T,pass,passdc,1e6*sec/T);
}
