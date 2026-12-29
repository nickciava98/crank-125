/* k47_quoz (riga 14, giro 52): la distribuzione del 5-QUOZIENTE (multipartizione esatta, hash a 59 bit)
   e del 5-NUCLEO dentro le celle di Garvan (c1,c2): per ogni coppia di celle con lo stesso c2 confronta
   i multinsiemi. Derivato da k42_depth2.c: test di candidati di PROFONDITA' 2 per la terza coordinata del
   passo induttivo 25 -> 125. Per ogni partizione di n (= 25n'+24) enumerata:
     - cella di Garvan garvan25 in {0..24}   (identica a k39.c, validata)
     - 5-quoziente Q^0..Q^4 ricostruito dall'abaco bilanciato (c = B/5 perle per runner)
     - una batteria di candidati terza-coordinata t3 in Z/5, non lineari, choice-free,
       funzioni del 5-quoziente (quindi di profondita' 2, fuori dalla classe lineare
       di Teorema G gia' esclusa).
   Un candidato "passa" se e' equidistribuito mod 5 DENTRO OGNI cella di Garvan:
   ogni cella (283580 a n=74) si divide in 5 classi uguali (56716).
   Uso: k42_depth2 n                                                        */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int n, lam[300];
static unsigned long long *KEY; static long long NK=0;
static long long cell_tot[25];
static long long total = 0;

static int fdiv(int a, int b){ int q=a/b; if((a%b!=0)&&((a<0)!=(b<0)))q--; return q; }
static int pmod(int a, int m){ int r=a%m; if(r<0)r+=m; return r; }

/* garvan_c3(mu, 5) su una partizione mu di lunghezza L (parti in mu[0..L-1], decr.) */
static int garvan_c3_part(const int*mu, int L){
  long T=0; int d[5]={0,0,0,0,0};
  for(int j=1;j<=L;j++){ int x=mu[j-1]-j; T+=(long)x*fdiv(x,5); d[pmod(x,5)]++; }
  int dummy[5]; for(int k=1;k<=5;k++){ int x=-L-k; dummy[pmod(x,5)]=fdiv(x,5); }
  long C=0; for(int i=1;i<5;i++) C+=(long)i*((long)d[i]*(d[i]+1)/2+(long)d[i]*dummy[i]);
  return pmod((int)((T-C)%5),5);
}
/* rank di Dyson = (parte max) - (numero di parti); mu decrescente, L parti (>0) */
static int dyson_rank(const int*mu, int L){ return (L==0)?0:(mu[0]-L); }
/* rvec mod 5 di una partizione: r[k] = #celle (i,j) con (j-i) mod5 == k */
static void rvec5(const int*mu,int L,int*r){
  r[0]=r[1]=r[2]=r[3]=r[4]=0;
  for(int i=0;i<L;i++){ int pi=mu[i]; int base=pmod(1-(i+1),5);
    int full=pi/5,rem=pi%5; for(int k=0;k<5;k++)r[k]+=full;
    for(int k=0;k<rem;k++)r[(base+k)%5]++; }
}

static int Q[5][300]; /* componenti del quoziente */
static int QL[5];     /* lunghezze */

static void leaf(int l){
  /* ---- garvan25 cell (come k39.c) ---- */
  int r[5]={0,0,0,0,0};
  for(int i=0;i<l;i++){ int pi=lam[i]; int base=pmod(1-(i+1),5);
    int full=pi/5,rem=pi%5; for(int k=0;k<5;k++)r[k]+=full;
    for(int k=0;k<rem;k++)r[(base+k)%5]++; }
  int c1g=pmod(2*r[1]-r[2]+r[3]-2*r[4],5);
  int gs=r[0]; for(int i=0;i<5;i++)gs-=r[i]*r[i]-r[i]*r[(i+1)%5];
  int c2g;
  if(pmod(gs,5)==0) c2g=pmod(r[2]-r[3],5);
  else c2g=garvan_c3_part(lam,l);
  int cell=c1g*5+c2g;

  /* ---- abaco (convenzione ctk.abacus) e 5-quoziente ----
     B = l + (-l)%5 (B=5 se l==0); L padded a B; beta_i = L_i + (B-1-i), i=0..B-1;
     run[rr] = livelli beta/5 con beta%5==rr, ordine decrescente;
     Q[rr]_j = run[rr]_j - (len(run[rr])-1-j), tengo i >0.  */
  int B = l + ((5 - l%5)%5); if(B==0)B=5;
  int lev[5][80]; int nb[5]={0,0,0,0,0};
  for(int i=0;i<B;i++){ int Li=(i<l)?lam[i]:0; int beta=Li+(B-1-i);
    int rr=beta%5; lev[rr][nb[rr]++]=beta/5; }
  for(int rr=0;rr<5;rr++){
    for(int a=1;a<nb[rr];a++){int v=lev[rr][a],b=a-1; while(b>=0&&lev[rr][b]<v){lev[rr][b+1]=lev[rr][b];b--;} lev[rr][b+1]=v;}
    int cc=nb[rr]; int L2=0;
    for(int j=0;j<cc;j++){ int p=lev[rr][j]-(cc-1-j); if(p>0)Q[rr][L2++]=p; }
    QL[rr]=L2;
  }

  unsigned long long h=1469598103934665603ULL, hc=1469598103934665603ULL;
  for(int k=0;k<5;k++){ h=(h^(0x100+k))*1099511628211ULL; for(int j=0;j<QL[k];j++) h=(h^(unsigned)Q[k][j])*1099511628211ULL; }
  /* nucleo: perle per runner relative (nb[k]-B/5), invariante del 5-core */
  for(int k=0;k<5;k++) hc=(hc^(unsigned)(nb[k]-B/5+1000))*1099511628211ULL;
  unsigned long long mode = 2;
  unsigned long long key = mode==0 ? h : mode==1 ? hc : (h ^ (hc*0x9E3779B97F4A7C15ULL));
  KEY[NK++]=((unsigned long long)cell<<59) | (key & ((1ULL<<59)-1));
  cell_tot[cell]++; total++;
}
static void rec(int rem,int maxp,int l){
  if(rem==0){ leaf(l); return; }
  int m=rem<maxp?rem:maxp;
  for(int p=m;p>=1;p--){ lam[l]=p; rec(rem-p,p,l+1); }
}
static int cmpu(const void*a,const void*b){ unsigned long long x=*(const unsigned long long*)a,y=*(const unsigned long long*)b; return x<y?-1:x>y; }
int main(int argc,char**argv){
  n=atoi(argv[1]); long long cap=atoll(argv[2]); KEY=malloc(cap*8);
  for(int l1=n;l1>=1;l1--){ lam[0]=l1; rec(n-l1,l1,1); }
  qsort(KEY,NK,8,cmpu);
  long long start[26]; int c=0; start[0]=0;
  for(long long i=0;i<NK;i++) while((int)(KEY[i]>>59)>c){ c++; start[c]=i; }
  while(c<25){ c++; start[c]=NK; }
  long long distinct=0; for(long long i=0;i<NK;i++) if(i==0||KEY[i]!=KEY[i-1]) distinct++;
  printf("n=%d 2=%d p(n)=%lld chiavi distinte (cella,dato)=%lld\n",n,2,total,distinct);
  int allsame=1;
  for(int j=0;j<5;j++) for(int a=1;a<5;a++){
    int C0=j, C1=a*5+j; long long L0=start[C0+1]-start[C0], L1=start[C1+1]-start[C1];
    int same = (L0==L1);
    for(long long t=0; same && t<L0; t++) if((KEY[start[C0]+t]<<5)!=(KEY[start[C1]+t]<<5)) same=0;
    if(!same) allsame=0;
    printf("  c2=%d: cella %2d vs %2d  multinsiemi %s\n", j, C0, C1, same?"UGUALI":"diversi");
  }
  printf("ESITO: %s\n", allsame?"in ogni cella la distribuzione dipende solo da c2":"dipende anche da c1");
  return 0;
}
