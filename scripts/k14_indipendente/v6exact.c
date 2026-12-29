/* exact check: D_e mod (z^5-1) coefficients mod a 62-bit prime, by direct product. input lines: e-3..e3 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
#define NM 124
int main(int argc,char**argv){
  u64 P=strtoull(argv[1],0,10); int e[7]; static u64 f[NM+1][5];
  while(scanf("%d %d %d %d %d %d %d",&e[0],&e[1],&e[2],&e[3],&e[4],&e[5],&e[6])==7){
    for(int n=0;n<=NM;n++)for(int r=0;r<5;r++)f[n][r]=0; f[0][0]=1;
    for(int idx=0;idx<7;idx++){int j=idx-3; int sh=((j%5)+5)%5;
      for(int k=1;k<=NM;k++)for(int t=0;t<abs(e[idx]);t++){
        if(e[idx]>0){for(int n=k;n<=NM;n++)for(int r=0;r<5;r++){u64 v=f[n][r]+f[n-k][(r-sh+5)%5]; if(v>=P)v-=P; f[n][r]=v;}}
        else{for(int n=NM;n>=k;n--)for(int r=0;r<5;r++){u64 x=f[n-k][(r-sh+5)%5]; u64 v=f[n][r]+P-x; if(v>=P)v-=P; f[n][r]=v;}}
      }}
    int Ns[3]={74,99,124};
    for(int i=0;i<3;i++){int N=Ns[i]; int eq=1; for(int r=1;r<5;r++) if(f[N][r]!=f[N][0]) eq=0;
      printf("%d %d %d %d %d %d %d N=%d eq=%d c0=%llu\n",e[0],e[1],e[2],e[3],e[4],e[5],e[6],N,eq,(unsigned long long)f[N][0]);}
  }
  return 0;}
