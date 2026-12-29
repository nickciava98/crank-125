/* D_e(zeta^t) mod P for t in {1,5}, N in {74,99,124}; prints per (e,N): nz1 nz5 flags for each prime */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
typedef uint64_t u64;
static u64 pw(u64 b,u64 e,u64 m){u64 r=1;b%=m;while(e){if(e&1)r=r*b%m;b=b*b%m;e>>=1;}return r;}
static int isprime(u64 m){ if(m<2)return 0; for(u64 q=2;q*q<=m;q++) if(m%q==0) return 0; return 1;}
#define NN 124
int main(){
  u64 PR[2]; int np=0; for(u64 p=1000000001ULL; np<2; p+=2) if(p%25==1 && isprime(p)) PR[np++]=p;
  u64 Z[2][25], INV[2][NN+1];
  for(int i=0;i<2;i++){ u64 P=PR[i], z=0;
    for(u64 g=2;;g++){ z=pw(g,(P-1)/25,P); if(pw(z,5,P)!=1 && pw(z,25,P)==1) break; }
    for(int r=0;r<25;r++) Z[i][r]=pw(z,r,P);
    for(int k=1;k<=NN;k++) INV[i][k]=pw(k,P-2,P);
  }
  int Ns[3]={74,99,124}; long cnt=0;
  int e[7];
  for(int code=0; code<823543; code++){
    int c=code,s=0; for(int j=0;j<7;j++){ e[j]=c%7-3; c/=7; s+=e[j]; }
    if(s!=1) continue; cnt++;
    printf("%d %d %d %d %d %d %d",e[0],e[1],e[2],e[3],e[4],e[5],e[6]);
    int res[3][2][2];
    for(int ip=0;ip<2;ip++) for(int it=0;it<2;it++){
      u64 P=PR[ip]; int t= it?5:1;
      u64 g[NN+1], b[NN+1], f[NN+1];
      for(int m=1;m<=NN;m++){ u64 v=0; for(int j=0;j<7;j++){ int jj=j-3; int ex=((t*jj*m)%25+25)%25; v=(v+(u64)(e[j]+P)%P*Z[ip][ex])%P; } g[m]=v; }
      for(int k=1;k<=NN;k++){ u64 v=0; for(int m=1;m<=k;m++) if(k%m==0) v=(v+(u64)(k/m)*g[m])%P; b[k]=v; }
      f[0]=1;
      for(int n=1;n<=NN;n++){ unsigned __int128 acc=0; for(int k=1;k<=n;k++) acc+=(unsigned __int128)b[k]*f[n-k]; f[n]=(u64)(acc%P)*INV[ip][n]%P; }
      for(int q=0;q<3;q++) res[q][ip][it]=(f[Ns[q]]!=0);
    }
    for(int q=0;q<3;q++) printf(" %d%d%d%d",res[q][0][0],res[q][1][0],res[q][0][1],res[q][1][1]);
    printf("\n");
  }
  fprintf(stderr,"count=%ld P=%llu,%llu\n",cnt,(unsigned long long)PR[0],(unsigned long long)PR[1]);
}
