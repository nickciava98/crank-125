/* V6 screening: D_e(w) in F_P for w of order 5 and 25, all e in {-5..5}^7, sum 1.
   usage: v6 P            -> full screen, writes candidates to stdout lines "Z5 N e..." / "Z25 N e..."
          v6 P single e-3..e3 NMAX -> prints a_n(w5), a_n(w25) for n=0..NMAX */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static u64 P;
static u64 pw(u64 a,u64 e){u64 r=1;a%=P;while(e){if(e&1)r=(u128)r*a%P;a=(u128)a*a%P;e>>=1;}return r;}
#define NM 124
static u64 T[2][7][NM+1], inv[NM+1], W[NM+1], A[NM+1];
static void series(int ri,const int*e,int nmax){
  for(int k=1;k<=nmax;k++){u64 s=0;for(int j=0;j<7;j++){ if(!e[j])continue; u64 t=T[ri][j][k]; u64 c=(e[j]>0)?(u64)e[j]:(u64)(P-(u64)(-e[j])); s=(s+(u128)c*t)%P;} W[k]=s;}
  A[0]=1;
  for(int n=1;n<=nmax;n++){u128 acc=0;for(int k=1;k<=n;k++)acc+=(u128)W[k]*A[n-k];A[n]=(u64)(acc%P)*inv[n]%P;}
}
int main(int argc,char**argv){
  P=strtoull(argv[1],0,10);
  if((P-1)%25){fprintf(stderr,"P!=1 mod 25\n");return 1;}
  u64 w25=0;
  for(u64 g=2;;g++){u64 x=pw(g,(P-1)/25); if(pw(x,5)!=1){w25=x;break;}}
  u64 w5=pw(w25,5);
  u64 ws[2]={w5,w25};
  fprintf(stderr,"P=%llu w5=%llu w25=%llu\n",(unsigned long long)P,(unsigned long long)w5,(unsigned long long)w25);
  for(int n=1;n<=NM;n++)inv[n]=pw(n,P-2);
  for(int ri=0;ri<2;ri++)for(int j=0;j<7;j++)for(int n=1;n<=NM;n++){
    int jj=j-3; u64 s=0;
    for(int m=1;m<=n;m++) if(n%m==0){ long ex=((long)jj*m)%25; if(ex<0)ex+=25; s=(s+(u64)(n/m)%P*pw(ws[ri],ex))%P; }
    T[ri][j][n]=s;}
  if(argc>2 && !strcmp(argv[2],"single")){
    int e[7];for(int j=0;j<7;j++)e[j]=atoi(argv[3+j]);int nmax=atoi(argv[10]);
    for(int ri=0;ri<2;ri++){series(ri,e,nmax);for(int n=0;n<=nmax;n++)printf("%d %d %llu\n",ri,n,(unsigned long long)A[n]);}
    return 0;}
  int Ns[3]={74,99,124}; long cnt=0, z5[3]={0}, z25[3]={0}, zb[3]={0};
  int e[7];
  for(e[0]=-5;e[0]<=5;e[0]++)for(e[1]=-5;e[1]<=5;e[1]++)for(e[2]=-5;e[2]<=5;e[2]++)for(e[3]=-5;e[3]<=5;e[3]++)
  for(e[4]=-5;e[4]<=5;e[4]++)for(e[5]=-5;e[5]<=5;e[5]++){
    int s=e[0]+e[1]+e[2]+e[3]+e[4]+e[5]; e[6]=1-s; if(e[6]<-5||e[6]>5)continue;
    cnt++;
    int f5[3],f25[3];
    series(0,e,NM); for(int i=0;i<3;i++)f5[i]=(A[Ns[i]]==0);
    series(1,e,NM); for(int i=0;i<3;i++)f25[i]=(A[Ns[i]]==0);
    for(int i=0;i<3;i++){
      if(f5[i]){z5[i]++;printf("Z5 %d %d %d %d %d %d %d %d\n",Ns[i],e[0],e[1],e[2],e[3],e[4],e[5],e[6]);}
      if(f25[i]){z25[i]++;printf("Z25 %d %d %d %d %d %d %d %d\n",Ns[i],e[0],e[1],e[2],e[3],e[4],e[5],e[6]);}
      if(f5[i]&&f25[i])zb[i]++;}
  }
  fprintf(stderr,"vectors=%ld\n",cnt);
  for(int i=0;i<3;i++)fprintf(stderr,"N=%d zero@w5=%ld zero@w25=%ld both=%ld\n",Ns[i],z5[i],z25[i],zb[i]);
  return 0;}
