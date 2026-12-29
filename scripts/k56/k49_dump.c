/* copia di k49/k49_gks2.c con l'opzione hdump <file> (giro 56) */
/* k49 (riga 14, giro 52), derivato da k43_depth2_dft.c: famiglia GKS-RICORSIVA di profondita' 2.
   Statistiche-base (10) sui componenti Q^0..Q^4 del 5-quoziente, con le etichette di GKS applicate un livello
   piu' in basso:  y = (kap(Q^0)..kap(Q^4), mu(Q^0)..mu(Q^4)) in (Z/5)^10, dove per una partizione P con cariche
   d e quoziente R (convenzione ctk.abacus): kap(P) = 4d_0 + d_1 + d_3 + 4d_4 (crank GKS sul 5-nucleo di P) e
   mu(P) = sum_r r |R_r| (seconda etichetta GKS).  Uso: k49_gks2 n [dump]
   Famiglia: tutte le forme Z/5-lineari L_a(y) = a.y, a in (Z/5)^10 (5^10 ~ 9.77e6).
   L_a e' within-cell equidistribuita mod 5 (dentro ogni cella di Garvan mod 25) sse
   per ogni cella C e ogni t in {1,2,3,4}:  F_C(chi_{t a}) = sum_y H2[C][y] w^{a.y t} = 0.
   Metodo: DFT di gruppo su (Z/5)^10 per ogni cella (radix-5, 10 assi), cella per cella
   si aggiorna maxabs[b] = max_C |F_C(chi_b)| e Ftot[b] = sum_C F_C(chi_b).
   Report: margine = min, sulle a globalmente equidistribuite (|Ftot[t a]|<eps t=1..4, a!=0),
   di max_{t=1..4} maxabs[t a].  margine 0 = esiste L within-cell equidistribuita.
   Uso: k43_depth2_dft n                                                     */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static int n, lam[300];
#define D 10
static long POW10; /* 5^10 */
static uint32_t *H2;   /* 25 * 5^10 */
static double *Fre, *Fim; /* buffer DFT di una cella: 5^10 complessi */
static double *maxabs;  /* 5^10 */
static double *Tre, *Tim; /* Ftot: 5^10 complessi */
static int Q[5][300]; static int QL[5];

static int fdiv(int a,int b){int q=a/b; if((a%b!=0)&&((a<0)!=(b<0)))q--; return q;}
static int pmod(int a,int m){int r=a%m; if(r<0)r+=m; return r;}
static int gc3_part(const int*mu,int L){
  long T=0; int d[5]={0,0,0,0,0};
  for(int j=1;j<=L;j++){int x=mu[j-1]-j; T+=(long)x*fdiv(x,5); d[pmod(x,5)]++;}
  int dummy[5]; for(int k=1;k<=5;k++){int x=-L-k; dummy[pmod(x,5)]=fdiv(x,5);}
  long C=0; for(int i=1;i<5;i++)C+=(long)i*((long)d[i]*(d[i]+1)/2+(long)d[i]*dummy[i]);
  return pmod((int)((T-C)%5),5);
}
static int dyson_rank(const int*mu,int L){return (L==0)?0:(mu[0]-L);}


/* abaco di una partizione P (decrescente, L parti): cariche d[5] e taglie del quoziente sz[5] (conv. ctk.abacus) */
static void abq(const int*P,int L,int*d,int*sz){
  int B=L+((5-L%5)%5); if(B==0)B=5;
  int lv[5][80]; int nb[5]={0,0,0,0,0};
  for(int i=0;i<B;i++){int Li=(i<L)?P[i]:0; int beta=Li+(B-1-i); int rr=beta%5; lv[rr][nb[rr]++]=beta/5;}
  for(int rr=0;rr<5;rr++){
    for(int a=1;a<nb[rr];a++){int v=lv[rr][a],b=a-1; while(b>=0&&lv[rr][b]<v){lv[rr][b+1]=lv[rr][b];b--;} lv[rr][b+1]=v;}
    int s=0; for(int j=0;j<nb[rr];j++){int p=lv[rr][j]-(nb[rr]-1-j); if(p>0)s+=p;}
    d[rr]=nb[rr]-B/5; sz[rr]=s;
  }
}
static int DUMP=0;
static long long S2[45][25][25]; static long long CT[25];
static void leaf(int l){
  int r[5]={0,0,0,0,0};
  for(int i=0;i<l;i++){int pi=lam[i];int base=pmod(1-(i+1),5);
    int full=pi/5,rem=pi%5; for(int k=0;k<5;k++)r[k]+=full;
    for(int k=0;k<rem;k++)r[(base+k)%5]++;}
  int c1g=pmod(2*r[1]-r[2]+r[3]-2*r[4],5);
  int gs=r[0]; for(int i=0;i<5;i++)gs-=r[i]*r[i]-r[i]*r[(i+1)%5];
  int c2g; if(pmod(gs,5)==0)c2g=pmod(r[2]-r[3],5); else c2g=gc3_part(lam,l);
  int cell=c1g*5+c2g;
  int B=l+((5-l%5)%5); if(B==0)B=5;
  int lev[5][80]; int nb[5]={0,0,0,0,0};
  for(int i=0;i<B;i++){int Li=(i<l)?lam[i]:0; int beta=Li+(B-1-i); int rr=beta%5; lev[rr][nb[rr]++]=beta/5;}
  for(int rr=0;rr<5;rr++){
    for(int a=1;a<nb[rr];a++){int v=lev[rr][a],b=a-1; while(b>=0&&lev[rr][b]<v){lev[rr][b+1]=lev[rr][b];b--;} lev[rr][b+1]=v;}
    int cc=nb[rr]; int L2=0;
    for(int j=0;j<cc;j++){int p=lev[rr][j]-(cc-1-j); if(p>0)Q[rr][L2++]=p;}
    QL[rr]=L2;
  }
  int y[D];
  for(int k=0;k<5;k++){ int d[5],sz[5]; abq(Q[k],QL[k],d,sz);
    y[k]=pmod(4*d[0]+d[1]+d[3]+4*d[4],5);
    y[5+k]=pmod(sz[1]+2*sz[2]+3*sz[3]+4*sz[4],5); }
  if(DUMP){ for(int i=0;i<l;i++) printf("%d%c",lam[i],i<l-1?',':' '); printf("%d",cell); for(int d2=0;d2<D;d2++) printf(" %d",y[d2]); printf("\n"); return; }
  { int pi=0; for(int i=0;i<D;i++) for(int j=i+1;j<D;j++){ S2[pi][cell][y[i]*5+y[j]]++; pi++; } CT[cell]++; }
  long idx=0; for(int d=0;d<D;d++) idx=idx*5+y[d];
  H2[(long)cell*POW10+idx]++;
}
static void rec(int rem,int maxp,int l){
  if(rem==0){leaf(l);return;}
  int m=rem<maxp?rem:maxp;
  for(int p=m;p>=1;p--){lam[l]=p; rec(rem-p,p,l+1);}
}
/* radix-5 DFT in-place su Fre/Fim, 10 assi, segno +i (w=exp(2pi i/5)) */
static void dft5_all(void){
  double wr[5],wi[5];
  for(int t=0;t<5;t++){wr[t]=cos(2*M_PI*t/5);wi[t]=sin(2*M_PI*t/5);}
  long stride=1;
  for(int axis=0; axis<D; axis++){
    long blk=stride*5;
    for(long base=0; base<POW10; base+=blk){
      for(long off=0; off<stride; off++){
        double ar[5],ai[5];
        for(int s=0;s<5;s++){ long p=base+off+(long)s*stride; ar[s]=Fre[p]; ai[s]=Fim[p]; }
        for(int u=0;u<5;u++){
          double sr=0,si=0;
          for(int s=0;s<5;s++){ int e=(u*s)%5; sr+=ar[s]*wr[e]-ai[s]*wi[e]; si+=ar[s]*wi[e]+ai[s]*wr[e]; }
          long p=base+off+(long)u*stride; Fre[p]=sr; Fim[p]=si;
        }
      }
    }
    stride=blk;
  }
}
/* indice di t*a (mod 5 per cifra) a partire dall'indice di a */
static long scale_idx(long a, int t){
  int dig[D]; for(int d=D-1;d>=0;d--){dig[d]=a%5; a/=5;}
  long r=0; for(int d=0;d<D;d++) r=r*5+((dig[d]*t)%5);
  return r;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); DUMP=(argc>2&&!strcmp(argv[2],"dump"));
  if(DUMP){ for(int l1=n;l1>=1;l1--){lam[0]=l1; rec(n-l1,l1,1);} return 0; }
  POW10=1; for(int d=0;d<D;d++)POW10*=5;
  H2=calloc((size_t)25*POW10,sizeof(uint32_t));
  Fre=malloc((size_t)POW10*sizeof(double)); Fim=malloc((size_t)POW10*sizeof(double));
  maxabs=calloc((size_t)POW10,sizeof(double));
  Tre=calloc((size_t)POW10,sizeof(double)); Tim=calloc((size_t)POW10,sizeof(double));
  if(!H2||!Fre||!Fim||!maxabs||!Tre||!Tim){fprintf(stderr,"alloc fail\n");return 1;}
  for(int l1=n;l1>=1;l1--){lam[0]=l1; rec(n-l1,l1,1);}
  long long tot=0; for(int C=0;C<25;C++){long long s=0; for(long i=0;i<POW10;i++)s+=H2[(long)C*POW10+i]; if(C==0)fprintf(stderr,"cella0 tot=%lld\n",s); tot+=s;}
  fprintf(stderr,"done enum, total=%lld\n",tot);
  if(argc>2 && !strcmp(argv[2],"hdump")){ /* giro 56: istogramma globale per la decisione esatta */
    uint64_t *G=calloc((size_t)POW10,sizeof(uint64_t));
    for(int C=0;C<25;C++) for(long i=0;i<POW10;i++) G[i]+=H2[(long)C*POW10+i];
    FILE*f=fopen(argv[3],"wb"); fwrite(G,sizeof(uint64_t),POW10,f); fclose(f); return 0; }
  { char fn[64]; snprintf(fn,64,"k49/pair_%d.bin",n); FILE*f=fopen(fn,"wb"); fwrite(CT,sizeof CT,1,f); fwrite(S2,sizeof S2,1,f); fclose(f); }
  for(int C=0;C<25;C++){
    for(long i=0;i<POW10;i++){Fre[i]=H2[(long)C*POW10+i]; Fim[i]=0;}
    dft5_all();
    for(long i=0;i<POW10;i++){
      double m=hypot(Fre[i],Fim[i]); if(m>maxabs[i])maxabs[i]=m;
      Tre[i]+=Fre[i]; Tim[i]+=Fim[i];
    }
    fprintf(stderr,"cella %d DFT fatta\n",C);
  }
  if(argc>2 && !strcmp(argv[2],"query")){
    /* argv[3..12] = 10 cifre di a; stampa per t=1..4 maxabs e |Ftot| a chi_{t a} */
    long a=0; for(int d=0;d<D;d++) a=a*5+atoi(argv[3+d]);
    for(int t=1;t<=4;t++){ long b=scale_idx(a,t);
      printf("t=%d maxabs=%.6f |Ftot|=%.6f\n",t,maxabs[b],hypot(Tre[b],Tim[b])); }
    return 0;
  }
  /* sweep: a!=0, globalmente equidistribuita, minimo margine within-cell */
  double eps=1e-3;
  double best=1e18; long bestA=-1;
  long nglob=0;
  for(long a=1;a<POW10;a++){
    int gok=1;
    for(int t=1;t<=4;t++){ long b=scale_idx(a,t); if(hypot(Tre[b],Tim[b])>eps){gok=0;break;} }
    if(!gok)continue;
    nglob++;
    double worst=0;
    for(int t=1;t<=4;t++){ long b=scale_idx(a,t); if(maxabs[b]>worst)worst=maxabs[b]; }
    if(worst<best){best=worst;bestA=a;}
  }
  printf("n=%d  forme globalmente equidistribuite (a!=0): %ld\n",n,nglob);
  printf("margine within-cell = min max_t maxabs[t a] = %.3f  (a idx %ld)\n",best,bestA);
  printf(best<1.0?"ESISTE L within-cell equidistribuita (margine ~0)\n":"NESSUNA L within-cell equidistribuita (margine grande)\n");
  return 0;
}
