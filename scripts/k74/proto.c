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
    for(int q=0;q<S;q++)for(int l=0;l<2;l++){d[q][l]=xr()%S;a[q][l]=xr()%5;}
    static uint64_t u[N+1][8][5];
    for(int n=0;n<=N;n++)for(int q=0;q<S;q++)for(int j=0;j<5;j++)u[n][q][j]=0;
    u[0][0][0]=1;
    for(int n=1;n<=N;n++)for(int q=0;q<S;q++)for(int l=0;l<2;l++){int m=n-(l+1); if(m<0)continue;
      int p=d[q][l], r=a[q][l]; for(int j=0;j<5;j++) u[n][p][(j+r)%5]+=u[m][q][j];}
    // f-loop
    int f[8]={0}; long np=0;
    int tot=1; for(int q=1;q<S;q++)tot*=5;
    for(int k=0;k<tot;k++){int kk=k; for(int q=1;q<S;q++){f[q]=kk%5;kk/=5;}
      uint64_t x[5]={0,0,0,0,0};
      for(int q=0;q<S;q++)for(int j=0;j<5;j++)x[(j+f[q])%5]+=u[N][q][j];
      int ok=1; for(int j=1;j<5;j++){uint64_t dd=x[j]-x[0]; if(!(dd<=B || dd>=(uint64_t)0-B)){ok=0;break;}}
      if(ok)np++;}
    pass+=np; if(np)passdc++;
  }
  double sec=(double)(clock()-t0)/CLOCKS_PER_SEC;
  printf("S=%d prove=%ld (delta,c,f) che passano=%ld, (delta,c) con almeno un f=%ld, %.2f us per (delta,c)\n",S,T,pass,passdc,1e6*sec/T);
}
