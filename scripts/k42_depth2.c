/* Riga 14 / righe 2,10: test di candidati di PROFONDITA' 2 per la terza coordinata del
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
#define NCAND 8
/* cnt[cand][cell*5 + v] */
static long long cnt[NCAND][25*5];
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

  /* ---- candidati terza coordinata (Z/5), funzioni del quoziente ---- */
  int t3[NCAND];
  /* 0: rank di Q^0 */
  t3[0]=pmod(dyson_rank(Q[0],QL[0]),5);
  /* 1: somma dei rank */
  { int s=0; for(int k=0;k<5;k++)s+=dyson_rank(Q[k],QL[k]); t3[1]=pmod(s,5); }
  /* 2: somma pesata k*rank(Q^k) */
  { int s=0; for(int k=0;k<5;k++)s+=k*dyson_rank(Q[k],QL[k]); t3[2]=pmod(s,5); }
  /* 3: somma dei garvan_c3 dei componenti */
  { int s=0; for(int k=0;k<5;k++)s+=garvan_c3_part(Q[k],QL[k]); t3[3]=pmod(s,5); }
  /* 4: garvan_c3 di Q^0 */
  t3[4]=garvan_c3_part(Q[0],QL[0]);
  /* 5: c1-type (rvec) del quoziente "merge" (concateno le parti, ordine non conta per rvec? conta l'indice i)
        uso invece somma dei c1-type dei componenti */
  { int s=0; for(int k=0;k<5;k++){ int rr[5]; rvec5(Q[k],QL[k],rr);
      s+=2*rr[1]-rr[2]+rr[3]-2*rr[4]; } t3[5]=pmod(s,5); }
  /* 6: somma pesata k*garvan_c3(Q^k) */
  { int s=0; for(int k=0;k<5;k++)s+=k*garvan_c3_part(Q[k],QL[k]); t3[6]=pmod(s,5); }
  /* 7: garvan_c3 di Q^0 + 2*garvan_c3 di Q^1 (combinazione non simmetrica) */
  t3[7]=pmod(garvan_c3_part(Q[0],QL[0])+2*garvan_c3_part(Q[1],QL[1]),5);

  for(int a=0;a<NCAND;a++) cnt[a][cell*5+t3[a]]++;
  cell_tot[cell]++; total++;
}
static void rec(int rem,int maxp,int l){
  if(rem==0){ leaf(l); return; }
  int m=rem<maxp?rem:maxp;
  for(int p=m;p>=1;p--){ lam[l]=p; rec(rem-p,p,l+1); }
}
int main(int argc,char**argv){
  n=atoi(argv[1]);
  int dump = (argc>2 && !strcmp(argv[2],"dump"));
  memset(cnt,0,sizeof(cnt)); memset(cell_tot,0,sizeof(cell_tot));
  for(int l1=n;l1>=1;l1--){ lam[0]=l1; rec(n-l1,l1,1); }
  fprintf(stderr,"done %lld partitions (n=%d)\n",total,n);
  if(dump){
    for(int a=0;a<NCAND;a++) for(int C=0;C<25;C++) for(int v=0;v<5;v++)
      printf("%d %d %d %lld\n",a,C,v,cnt[a][C*5+v]);
    return 0;
  }
  /* report: per candidato, max scarto dall'equidistribuzione within-cell */
  for(int a=0;a<NCAND;a++){
    long long worst=0; int wc=0;
    int ok=1;
    for(int C=0;C<25;C++){
      long long tot=cell_tot[C]; if(tot==0)continue;
      long long per=tot/5;
      for(int v=0;v<5;v++){ long long d=cnt[a][C*5+v]-per; if(d<0)d=-d; if(d>worst){worst=d;wc=C;} }
      /* equidistribuito within-cell solo se tot%5==0 e tutte le 5 classi == per */
      if(tot%5!=0) ok=0;
      for(int v=0;v<5;v++) if(cnt[a][C*5+v]!=per) ok=0;
    }
    printf("cand %d: within-cell %s  (max scarto %lld sulla cella %d)\n",
           a, ok?"EQUIDISTRIBUITO":"no", worst, wc);
  }
  return 0;
}
