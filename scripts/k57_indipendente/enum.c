/* Enumerate all partitions of n; per partition compute 5-quotient sizes (abacus, B multiple of 5 >= len),
   5-core (by sliding beads), GKS crank from content counts. Histogram over (|q_r| mod 5)_r x crank.
   Also checks |lambda| = |core| + 5 sum|q_r| and crank(lambda) == crank(core). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, part[200], len;
static long long hist[3125*5];
static long long cnt=0, bad_size=0, bad_crank=0;
static int crank_of(const int *lam, int l){
  long r[5]={0};
  for(int i=1;i<=l;i++) for(int j=1;j<=lam[i-1];j++){ int c=((j-i)%5+5)%5; r[c]++; }
  long c = r[1]+2*r[2]-2*r[3]-r[4];
  return (int)(((c%5)+5)%5);
}
static void process(void){
  int l=len; int B=((l+4)/5)*5; if(B==0) B=5;
  int beta[256]; for(int i=1;i<=B;i++){ int li = i<=l?part[i-1]:0; beta[i-1]=li+B-i; }
  int qs[5]; int cnts[5]={0}; long tot=0;
  for(int r=0;r<5;r++){
    int pos[256],k=0;
    for(int i=0;i<B;i++) if(beta[i]%5==r) pos[k++]=beta[i]/5; /* beta descending -> pos descending */
    long s=0; for(int j=1;j<=k;j++) s+= pos[j-1]-(k-j);
    qs[r]=(int)s; cnts[r]=k; tot+=s;
  }
  /* core: thread r has beads at 0..cnts[r]-1 */
  int cb[256],m=0;
  for(int r=0;r<5;r++) for(int p=0;p<cnts[r];p++) cb[m++]=5*p+r;
  /* sort descending */
  for(int a=0;a<m;a++) for(int b=a+1;b<m;b++) if(cb[b]>cb[a]){int t=cb[a];cb[a]=cb[b];cb[b]=t;}
  int core[256]; int cl=0; long csz=0;
  for(int i=1;i<=m;i++){ int v=cb[i-1]-(B-i); core[i-1]=v; if(v>0){cl=i; csz+=v;} }
  if(csz+5*tot!=n) bad_size++;
  int c=crank_of(part,l);
  if(crank_of(core,cl)!=c) bad_crank++;
  int key=0; for(int r=0;r<5;r++) key=key*5+(qs[r]%5);
  hist[key*5+c]++; cnt++;
}
static void gen(int rem,int maxp){
  if(rem==0){ process(); return; }
  for(int p=(rem<maxp?rem:maxp);p>=1;p--){ part[len++]=p; gen(rem-p,p); len--; }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); len=0; gen(n,n);
  fprintf(stderr,"n=%d partitions=%lld bad_size=%lld bad_crank(core)=%lld\n",n,cnt,bad_size,bad_crank);
  printf("%d %lld %lld %lld\n",n,cnt,bad_size,bad_crank);
  for(int i=0;i<3125*5;i++) printf("%lld\n",hist[i]);
  return 0;
}
