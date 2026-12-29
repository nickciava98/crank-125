/* k46_full (riga 14, giro 52): ostruzione di SOVRACCARICO. Per ogni partizione: cella di Garvan e
   chiave base 5 di 19 coordinate mod 5: d1 = (c1..c4, m0..m4) di profondita' 1 (come k39.c) e
   d2 = (rank(Q^j), gc3(Q^j)), j=0..4. Per una proiezione P delle coordinate: se una fibra
   (cella, P-valore) ha > |C|/5 elementi, nessuna funzione di P (anche dipendente dalla cella)
   e' equidistribuita mod 5 dentro ogni cella.  Uso: k46_full n.  Derivato da k42: test di candidati di PROFONDITA' 2 per la terza coordinata del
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
static unsigned long long *KEY; static long long NK=0, CAPK;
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

  unsigned long long key=0;
  for(int k=1;k<5;k++) key=key*5+pmod(nb[k]-B/5,5);
  for(int k=0;k<5;k++){ int s=0; for(int j=0;j<QL[k];j++) s+=Q[k][j]; key=key*5+pmod(s,5); }
  for(int k=0;k<5;k++) key=key*5+pmod(dyson_rank(Q[k],QL[k]),5);
  for(int k=0;k<5;k++) key=key*5+garvan_c3_part(Q[k],QL[k]);
  KEY[NK++]=(unsigned long long)cell*19073486328125ULL+key;
  cell_tot[cell]++; total++;
}
static void rec(int rem,int maxp,int l){
  if(rem==0){ leaf(l); return; }
  int m=rem<maxp?rem:maxp;
  for(int p=m;p>=1;p--){ lam[l]=p; rec(rem-p,p,l+1); }
}
static int cmpu(const void*a,const void*b){ unsigned long long x=*(const unsigned long long*)a,y=*(const unsigned long long*)b; return x<y?-1:x>y; }
/* proiezione: mask di 19 bit, bit i = coordinata i (0=c1 .. 3=c4, 4..8=m0..m4, 9..13=r0..r4, 14..18=g0..g4) */
static void project(unsigned mask, const char*name, unsigned long long*buf){
  for(long long i=0;i<NK;i++){
    unsigned long long cell=KEY[i]/19073486328125ULL, k=KEY[i]%19073486328125ULL, out=0;
    int dig[19]; for(int p=18;p>=0;p--){ dig[p]=k%5; k/=5; }
    for(int p=0;p<19;p++) if(mask>>p&1) out=out*5+dig[p];
    buf[i]=cell*19073486328125ULL+out;
  }
  qsort(buf,NK,8,cmpu);
  long long q=cell_tot[0]/5, best=0, over=0, run=1; unsigned long long bk=0;
  for(long long i=1;i<=NK;i++){
    if(i<NK && buf[i]==buf[i-1]) run++;
    else { if(run>best){best=run;bk=buf[i-1];} if(run>q) over++; run=1; }
  }
  printf("%-28s fibra max %lld (cella %llu) vs q=%lld  ratio %.4f  fibre sovraccariche %lld  -> %s\n",
    name,best,bk/19073486328125ULL,q,(double)best/q,over, best>q?"ESCLUSA (sovraccarico)":"non decisa");
}
/* marginali su tutte le 19 coordinate: S1[19][25][5], S2[171][25][25], S3[969][25][125] */
static long long T1[19][25][5], T2[171][25][25], T3[969][25][125];
static void marginals(const char*fn, unsigned long long*buf){
  for(long long i=0;i<NK;i++) buf[i]=KEY[i];
  qsort(buf,NK,8,cmpu);
  long long run=1;
  for(long long i=1;i<=NK;i++){
    if(i<NK && buf[i]==buf[i-1]){ run++; continue; }
    unsigned long long cell=buf[i-1]/19073486328125ULL, k=buf[i-1]%19073486328125ULL;
    int d[19]; for(int p=18;p>=0;p--){ d[p]=k%5; k/=5; }
    int a=0,b=0;
    for(int x=0;x<19;x++){ T1[x][cell][d[x]]+=run;
      for(int y=x+1;y<19;y++){ T2[a][cell][d[x]*5+d[y]]+=run; a++;
        for(int z=y+1;z<19;z++){ T3[b][cell][(d[x]*5+d[y])*5+d[z]]+=run; b++; } } }
    run=1;
  }
  FILE*f=fopen(fn,"wb"); fwrite(cell_tot,sizeof(cell_tot),1,f); fwrite(T1,sizeof T1,1,f); fwrite(T2,sizeof T2,1,f); fwrite(T3,sizeof T3,1,f); fclose(f);
}
int main(int argc,char**argv){
  n=atoi(argv[1]); CAPK=atoll(argv[2]);
  KEY=malloc(CAPK*8); unsigned long long*buf=malloc(CAPK*8);
  for(int l1=n;l1>=1;l1--){ lam[0]=l1; rec(n-l1,l1,1); }
  fprintf(stderr,"done %lld partitions (n=%d)\n",total,n);
  for(int C=1;C<25;C++) if(cell_tot[C]!=cell_tot[0]){ puts("celle diseguali"); return 2; }
  printf("n=%d p(n)=%lld |C|=%lld q=|C|/5=%lld\n",n,total,cell_tot[0],cell_tot[0]/5);
  project(0x7FE00u,"d2 (r0..r4,g0..g4)",buf);
  project(0x003E00u,"d2 rank (r0..r4)",buf);
  project(0x7C000u,"d2 gc3 (g0..g4)",buf);
  project(0x001FFu,"d1 (c1..c4,m0..m4)",buf);
  project(0x7FFFFu,"d1+d2 (19 coordinate)",buf);
  if(argc>3) marginals(argv[3],buf);
  return 0;
}
