/* usage: v5mod25 cores.txt surv.txt ; counts (a mod 25 with a0=0, multiset b mod 25) with s equidistributed mod 25 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64; typedef int64_t i64;
static u64 pw(u64 b,u64 e,u64 m){u64 r=1;b%=m;while(e){if(e&1)r=r*b%m;b=b*b%m;e>>=1;}return r;}
static int isprime(u64 m){for(u64 q=2;q*q<=m;q++) if(m%q==0) return 0; return m>1;}
#define MAXK 30
int n,K,nc; int C[20000][5]; int CK[20000]; i64 pp[MAXK];
u64 PR[2], Z[2][25];
int NB=0; int Bt[120000][5]; u64 *Bh[2]; /* Bh[ip][b*(K+1)+k] */
int grpIdx[3125]; /* reduced multiset code -> group */
int *grp[126]; int gsz[126];
i64 *Bex[120000];
static int redcode(const int*b){ int t[5]; for(int i=0;i<5;i++) t[i]=b[i]%5; /* sort */
  for(int i=0;i<5;i++) for(int j=i+1;j<5;j++) if(t[j]<t[i]){int x=t[i];t[i]=t[j];t[j]=x;}
  int c=0; for(int i=0;i<5;i++) c=c*5+t[i]; return c; }
static void polymul_mod(u64*a,const u64*b,u64 P){ u64 r[MAXK]={0}; for(int i=0;i<=K;i++) if(a[i]) for(int j=0;j+i<=K;j++) r[i+j]=(r[i+j]+a[i]*b[j])%P; memcpy(a,r,sizeof(u64)*(K+1)); }
static i64* exactB(int bi){
  if(Bex[bi]) return Bex[bi];
  i64 *poly=calloc((K+1)*25,8), *nw=malloc((K+1)*25*8); poly[0]=1;
  for(int r=0;r<5;r++){ int br=Bt[bi][r]; memset(nw,0,(K+1)*25*8);
    for(int i=0;i<=K;i++) for(int u=0;u<25;u++){ i64 v=poly[i*25+u]; if(!v) continue;
      for(int m=0;m+i<=K;m++) nw[(i+m)*25+(u+br*m)%25]+=v*pp[m]; }
    memcpy(poly,nw,(K+1)*25*8); }
  free(nw); Bex[bi]=poly; return poly; }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); fscanf(f,"%d %d %d",&n,&K,&nc); for(int i=0;i<=K;i++) fscanf(f,"%lld",&pp[i]);
  for(int i=0;i<nc;i++){ for(int j=0;j<5;j++) fscanf(f,"%d",&C[i][j]); fscanf(f,"%d",&CK[i]); } fclose(f);
  int np=0; for(u64 p=(1ULL<<28)-1; np<2; p-=2) if(p%25==1 && isprime(p)) PR[np++]=p;
  for(int ip=0;ip<2;ip++){ u64 P=PR[ip],z; for(u64 g=2;;g++){ z=pw(g,(P-1)/25,P); if(pw(z,5,P)!=1) break; } for(int r=0;r<25;r++) Z[ip][r]=pw(z,r,P); }
  /* multisets b mod 25 */
  for(int b0=0;b0<25;b0++) for(int b1=b0;b1<25;b1++) for(int b2=b1;b2<25;b2++) for(int b3=b2;b3<25;b3++) for(int b4=b3;b4<25;b4++){ int*t=Bt[NB++]; t[0]=b0;t[1]=b1;t[2]=b2;t[3]=b3;t[4]=b4; }
  int ng=0; memset(grpIdx,-1,sizeof grpIdx);
  for(int i=0;i<NB;i++){ int c=redcode(Bt[i]); if(grpIdx[c]<0){ grpIdx[c]=ng; grp[ng]=malloc(sizeof(int)*NB); gsz[ng]=0; ng++; } int g=grpIdx[c]; grp[g][gsz[g]++]=i; }
  for(int ip=0;ip<2;ip++){ u64 P=PR[ip]; Bh[ip]=malloc(sizeof(u64)*NB*(K+1));
    for(int i=0;i<NB;i++){ u64 acc[MAXK]={0}; acc[0]=1;
      for(int r=0;r<5;r++){ u64 q[MAXK]; for(int m=0;m<=K;m++) q[m]=(u64)pp[m]%P*Z[ip][(Bt[i][r]*m)%25]%P; polymul_mod(acc,q,P); }
      memcpy(Bh[ip]+(size_t)i*(K+1),acc,sizeof(u64)*(K+1)); } }
  fprintf(stderr,"multisets=%d groups=%d cores=%d P=%llu,%llu\n",NB,ng,nc,(unsigned long long)PR[0],(unsigned long long)PR[1]);
  f=fopen(argv[2],"r"); int s[9]; long long tested=0,cand=0,exact=0,anz=0; long long hist_a0[2]={0,0};
  while(fscanf(f,"%d %d %d %d %d %d %d %d %d",&s[0],&s[1],&s[2],&s[3],&s[4],&s[5],&s[6],&s[7],&s[8])==9){
    int g=grpIdx[redcode(s+4)];
    for(int lift=0;lift<625;lift++){
      int a[5]={0}; int l=lift; for(int j=1;j<5;j++){ a[j]=s[j-1]+5*(l%5); l/=5; }
      u64 Ah[2][MAXK]; i64 Aex[MAXK][25]; memset(Ah,0,sizeof Ah); memset(Aex,0,sizeof Aex);
      for(int i=0;i<nc;i++){ int e=0; for(int j=0;j<5;j++) e+=a[j]*C[i][j]; e=((e%25)+25)%25;
        Aex[CK[i]][e]++; for(int ip=0;ip<2;ip++) Ah[ip][CK[i]]=(Ah[ip][CK[i]]+Z[ip][e])%PR[ip]; }
      int azero = (a[1]%5==0&&a[2]%5==0&&a[3]%5==0&&a[4]%5==0);
      for(int t=0;t<gsz[g];t++){ int bi=grp[g][t]; tested++;
        int ok=1;
        for(int ip=0;ip<2&&ok;ip++){ unsigned __int128 acc=0; const u64*B=Bh[ip]+(size_t)bi*(K+1); for(int k=0;k<=K;k++) acc+=(unsigned __int128)Ah[ip][k]*B[k]; if(acc%PR[ip]) ok=0; }
        if(!ok) continue; cand++;
        i64*Be=exactB(bi); i64 dist[25]={0};
        for(int k=0;k<=K;k++){ int kk=K-k; /* core level k pairs with quotient size k */
          for(int r1=0;r1<25;r1++) if(Aex[k][r1]) for(int r2=0;r2<25;r2++) dist[(r1+r2)%25]+=Aex[k][r1]*Be[k*25+r2]; (void)kk; }
        int eq=1; for(int r=1;r<25;r++) if(dist[r]!=dist[0]) eq=0;
        if(eq){ exact++; if(!azero) anz++; }
      }
    }
  }
  printf("n=%d tested_pairs=%lld modP_candidates=%lld exact_equidistributed_mod25=%lld of_which_a_not_0_mod5=%lld\n",n,tested,cand,exact,anz);
}
