/* V7: statistics s = a.c + b.m mod 125 on P_124 via core/quotient model.
   S(w) = sum_M C_a[M] * Q_b[M],  C_a[M] = sum_{c: |c|=124-5M} w^{a.c},  Q_b[M] = [y^M] prod_r sum_m p(m) w^{b_r m} y^m.
   usage: v7 P single a1 a2 a3 a4 b0 b1 b2 b3 b4   -> S(w5),S(w25),S(w125) mod P
          v7 P full                                -> level 5 / 25 / 125 search */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
typedef uint64_t u64; typedef int64_t i64; typedef unsigned __int128 u128;
#define NN 124
#define MM 25
static u64 P;
static u64 pw(u64 a,u64 e){u64 r=1;a%=P;while(e){if(e&1)r=(u128)r*a%P;a=(u128)a*a%P;e>>=1;}return r;}
static int NC; static int CC[20000][5]; static int CMv[20000];
static i64 pp[MM];
static u64 W125[125]; /* powers of w125 */
static double now(){return (double)clock()/CLOCKS_PER_SEC;}
static int md(int x,int L){x%=L;return x<0?x+L:x;}
/* F_P: C vector at level L (w = w125^(125/L)), a given mod L */
static void Cvec(const int*a,int L,u64*out){
  int st=125/L; for(int M=0;M<MM;M++)out[M]=0;
  for(int i=0;i<NC;i++){int s=0;for(int r=1;r<5;r++)s+=a[r-1]*CC[i][r]; out[CMv[i]]+=W125[md(s,L)*st];}
  for(int M=0;M<MM;M++)out[M]%=P;}
static void Qvec(const int*b,int L,u64*out){
  int st=125/L; u64 cur[MM],nx[MM]; for(int M=0;M<MM;M++)cur[M]=0; cur[0]=1;
  for(int r=0;r<5;r++){u64 f[MM]; for(int m=0;m<MM;m++)f[m]=(u64)pp[m]%P*W125[md(b[r]*m,L)*st]%P;
    for(int M=0;M<MM;M++){u128 s=0;for(int m=0;m<=M;m++)s+=(u128)f[m]*cur[M-m];nx[M]=(u64)(s%P);} memcpy(cur,nx,sizeof cur);}
  memcpy(out,cur,sizeof cur);}
static u64 dot(const u64*x,const u64*y){u64 s=0;for(int M=0;M<MM;M++)s+=x[M]*y[M];return s%P;} /* P<2^29: 25*2^58<2^63 */
/* exact integer count vectors mod z^L - 1 */
static void Cexact(const int*a,int L,i64*out){memset(out,0,sizeof(i64)*MM*L);
  for(int i=0;i<NC;i++){int s=0;for(int r=1;r<5;r++)s+=a[r-1]*CC[i][r]; out[CMv[i]*L+md(s,L)]++;}}
static void Qexact(const int*b,int L,i64*out){ /* out[M*L+t] */
  static i64 cur[MM*125],nx[MM*125]; memset(cur,0,sizeof(i64)*MM*L); cur[0]=1;
  for(int r=0;r<5;r++){memset(nx,0,sizeof(i64)*MM*L);
    for(int M=0;M<MM;M++)for(int t=0;t<L;t++){i64 v=cur[M*L+t]; if(!v)continue;
      for(int m=0;M+m<MM;m++) nx[(M+m)*L+md(t+b[r]*m,L)]+=v*pp[m];}
    memcpy(cur,nx,sizeof(i64)*MM*L);}
  memcpy(out,cur,sizeof(i64)*MM*L);}
static int exact_equi(const int*a,const int*b,int L){
  static i64 C[MM*125],Q[MM*125]; i64 N[125]; Cexact(a,L,C); Qexact(b,L,Q); memset(N,0,sizeof N);
  for(int M=0;M<MM;M++)for(int t1=0;t1<L;t1++){i64 c=C[M*L+t1]; if(!c)continue; for(int t2=0;t2<L;t2++)N[(t1+t2)%L]+=c*Q[M*L+t2];}
  i64 tot=0; for(int t=0;t<L;t++)tot+=N[t]; if(tot!=2841940500LL){fprintf(stderr,"TOTAL WRONG %lld\n",(long long)tot);exit(2);}
  for(int t=1;t<L;t++)if(N[t]!=N[0])return 0; return 1;}
/* multisets of size 5 from 0..L-1, sorted */
static int msets(int L,int (*out)[5]){int n=0;int b[5];
  for(b[0]=0;b[0]<L;b[0]++)for(b[1]=b[0];b[1]<L;b[1]++)for(b[2]=b[1];b[2]<L;b[2]++)for(b[3]=b[2];b[3]<L;b[3]++)for(b[4]=b[3];b[4]<L;b[4]++){memcpy(out[n],b,sizeof b);n++;}
  return n;}
static int cmpi(const void*x,const void*y){return *(int*)x-*(int*)y;}
static int msidx25(int*b){ /* index of sorted multiset mod 25 via table */ return 0;}
int main(int argc,char**argv){
  P=strtoull(argv[1],0,10); if((P-1)%125||P>=(1ULL<<29)){fprintf(stderr,"bad P\n");return 1;}
  u64 w=0; for(u64 g=2;;g++){u64 x=pw(g,(P-1)/125); if(pw(x,25)!=1){w=x;break;}}
  for(int i=0;i<125;i++)W125[i]=pw(w,i);
  /* cores */
  int R=20; NC=0;
  for(int c1=-R;c1<=R;c1++)for(int c2=-R;c2<=R;c2++)for(int c3=-R;c3<=R;c3++)for(int c4=-R;c4<=R;c4++){
    int c0=-(c1+c2+c3+c4); int c[5]={c0,c1,c2,c3,c4}; int sq=0,lin=0; for(int r=0;r<5;r++){sq+=c[r]*c[r];lin+=r*c[r];}
    int t=5*sq/2+lin; if(t>NN||(NN-t)%5)continue; if(NC>=20000){fprintf(stderr,"too many cores\n");return 1;}
    memcpy(CC[NC],c,sizeof c); CMv[NC]=(NN-t)/5; NC++;}
  /* p(m) */
  pp[0]=1; for(int n=1;n<MM;n++){i64 s=0; for(int j=1;;j++){int g1=j*(3*j-1)/2,g2=j*(3*j+1)/2; if(g1>n)break; int sg=(j%2)?1:-1; s+=sg*pp[n-g1]; if(g2<=n)s+=sg*pp[n-g2];} pp[n]=s;}
  /* sanity: total count */
  { i64 tot=0; for(int i=0;i<NC;i++){ /* number of 5-multipartitions of M */ static i64 p5[MM]; static int done=0; if(!done){i64 cur[MM]={1};for(int r=0;r<5;r++){i64 nx[MM]={0};for(int M=0;M<MM;M++)for(int m=0;m+M<MM;m++)nx[M+m]+=cur[M]*pp[m];memcpy(cur,nx,sizeof cur);}memcpy(p5,cur,sizeof cur);done=1;} tot+=p5[CMv[i]];}
    fprintf(stderr,"P=%llu w125=%llu cores(|c|<=124,|c|=4 mod 5)=%d  sum over cores of #quotients = %lld (p(124)=2841940500)\n",(unsigned long long)P,(unsigned long long)w,NC,(long long)tot);}
  if(!strcmp(argv[2],"single")){int a[4],b[5];for(int i=0;i<4;i++)a[i]=atoi(argv[3+i]);for(int i=0;i<5;i++)b[i]=atoi(argv[7+i]);
    int Ls[3]={5,25,125}; for(int k=0;k<3;k++){u64 C[MM],Q[MM];int aL[4],bL[5];for(int i=0;i<4;i++)aL[i]=md(a[i],Ls[k]);for(int i=0;i<5;i++)bL[i]=md(b[i],Ls[k]);
      Cvec(aL,Ls[k],C);Qvec(bL,Ls[k],Q);printf("%d %llu\n",Ls[k],(unsigned long long)dot(C,Q));}
    return 0;}
  double t0=now();
  /* ---------- level 5, exact ---------- */
  static int MS5[200][5]; int n5=msets(5,MS5);
  static unsigned char good5[625][200]; long ng5=0, ng5a0=0;
  for(int ai=0;ai<625;ai++){int a[4]={ai%5,ai/5%5,ai/25%5,ai/125}; for(int bi=0;bi<n5;bi++){good5[ai][bi]=exact_equi(a,MS5[bi],5); if(good5[ai][bi]){ng5++; if(ai==0)ng5a0++;}}}
  printf("LEVEL5 multisets=%d  pairs(a mod 5, multiset b mod 5) equidistributed mod 5 = %ld (of %d)  [with a=0: %ld]  t=%.1fs\n",n5,ng5,625*n5,ng5a0,now()-t0);
  /* ---------- level 25 ---------- */
  static int MS25[120000][5]; int n25=msets(25,MS25);
  /* group multisets mod 25 by their reduction mod 5 (sorted) */
  int *grp=malloc(sizeof(int)*n25);
  for(int i=0;i<n25;i++){int r[5];for(int k=0;k<5;k++)r[k]=MS25[i][k]%5; qsort(r,5,sizeof(int),cmpi);
    for(int j=0;j<n5;j++)if(!memcmp(r,MS5[j],sizeof r)){grp[i]=j;break;}}
  u64 (*Q25)[MM]=malloc(sizeof(u64)*MM*n25); for(int i=0;i<n25;i++)Qvec(MS25[i],25,Q25[i]);
  u64 (*C25)[MM]=malloc(sizeof(u64)*MM*390625);
  for(int ai=0;ai<390625;ai++){int a[4]={ai%25,ai/25%25,ai/625%25,ai/15625}; Cvec(a,25,C25[ai]);}
  fprintf(stderr,"level25 tables done t=%.1fs\n",now()-t0);
  int *goodA=malloc(sizeof(int)*2000000), *goodB=malloc(sizeof(int)*2000000); long ncand=0;
  for(int ai=0;ai<390625;ai++){int a[4]={ai%25,ai/25%25,ai/625%25,ai/15625}; int a5=(a[0]%5)+5*(a[1]%5)+25*(a[2]%5)+125*(a[3]%5);
    for(int bi=0;bi<n25;bi++){ if(!good5[a5][grp[bi]])continue; if(dot(C25[ai],Q25[bi])==0){ if(ncand>=2000000){fprintf(stderr,"overflow\n");return 1;} goodA[ncand]=ai;goodB[ncand]=bi;ncand++;}}}
  printf("LEVEL25 F_P candidates (zero at w5 exactly and at w25 mod P) = %ld  t=%.1fs\n",ncand,now()-t0);
  long nex=0, nexa5=0; int *isg=malloc(sizeof(int)*ncand);
  for(long i=0;i<ncand;i++){int ai=goodA[i]; int a[4]={ai%25,ai/25%25,ai/625%25,ai/15625}; isg[i]=exact_equi(a,MS25[goodB[i]],25); if(isg[i]){nex++; if(a[0]%5==0&&a[1]%5==0&&a[2]%5==0&&a[3]%5==0)nexa5++;}}
  printf("LEVEL25 exact (integer counts mod z^25-1): equidistributed pairs (a mod 25, multiset b mod 25) = %ld ; of these with a = 0 mod 5: %ld  t=%.1fs\n",nex,nexa5,now()-t0);
  fflush(stdout);
  /* ---------- level 125 ---------- */
  /* orbit representatives under units u mod 25 acting on (a, multiset b) */
  long nrep=0, nz=0, ndots=0; int lim=(argc>3)?atoi(argv[3]):-1;
  static u64 CA[625][MM]; static u64 QB[3125][MM]; static int BB[3125][5];
  for(long i=0;i<ncand;i++){ if(!isg[i])continue;
    int ai=goodA[i]; int a[4]={ai%25,ai/25%25,ai/625%25,ai/15625}; int *b0=MS25[goodB[i]];
    /* is this the minimal element in its unit orbit? key = (ai, sorted b) lexicographic */
    int ismin=1;
    for(int u=2;u<25&&ismin;u++){ if(u%5==0)continue;
      int ua[4];for(int k=0;k<4;k++)ua[k]=a[k]*u%25; int uai=ua[0]+25*ua[1]+625*ua[2]+15625*ua[3];
      int ub[5];for(int k=0;k<5;k++)ub[k]=b0[k]*u%25; qsort(ub,5,sizeof(int),cmpi);
      if(uai<ai || (uai==ai && memcmp(ub,b0,sizeof ub)<0)){ /* memcmp on ints ok for small nonneg? use explicit */
        int lt=0; if(uai<ai)lt=1; else {for(int k=0;k<5;k++){if(ub[k]!=b0[k]){lt=ub[k]<b0[k];break;}}}
        if(lt)ismin=0;}
    }
    if(!ismin)continue;
    if(lim>=0 && nrep>=lim)break;
    nrep++;
    for(int a1=0;a1<625;a1++){int aa[4]={a[0]+25*(a1%5),a[1]+25*(a1/5%5),a[2]+25*(a1/25%5),a[3]+25*(a1/125)}; Cvec(aa,125,CA[a1]);}
    int nb=0;
    for(int b1=0;b1<3125;b1++){int d[5]={b1%5,b1/5%5,b1/25%5,b1/125%5,b1/625}; int ok=1;
      for(int k=0;k<4;k++) if(b0[k]==b0[k+1] && d[k]>d[k+1]) ok=0; if(!ok)continue;
      int bb[5];for(int k=0;k<5;k++)bb[k]=b0[k]+25*d[k]; Qvec(bb,125,QB[nb]); memcpy(BB[nb],bb,sizeof bb); nb++;}
    for(int x=0;x<625;x++)for(int y=0;y<nb;y++){ if(dot(CA[x],QB[y])==0){nz++; printf("ZERO125 %d %d %d %d %d %d %d %d %d\n",a[0]+25*(x%5),a[1]+25*(x/5%5),a[2]+25*(x/25%5),a[3]+25*(x/125),BB[y][0],BB[y][1],BB[y][2],BB[y][3],BB[y][4]);} }
    ndots+=625L*nb;
    if(nrep%1000==0){fprintf(stderr,"reps=%ld dots=%ld zeros=%ld t=%.1fs\n",nrep,ndots,nz,now()-t0);}
  }
  printf("LEVEL125 orbit representatives (units mod 25) = %ld ; lifts checked (a mod 125, multiset b mod 125) = %ld ; zeros of S(w125) mod P = %ld  t=%.1fs\n",nrep,ndots,nz,now()-t0);
  return 0;}
