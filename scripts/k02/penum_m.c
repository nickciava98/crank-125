/* Enumerates partitions of n with largest part in a given set, computes base statistics,
   accumulates the joint histogram of chosen statistics with chosen moduli.
   usage: penum n out.bin lam1_list(comma) stat:mod,stat:mod,...
   Statistics (all reduced mod 125 first, then mod the requested modulus):
   0 rank  1 crank  2 l (parts)  3 lambda1  4 durfee  5 omega (#1)  6 distinct parts
   7 BG-rank  8 #odd parts  9 n(lambda)=sum (i-1)lambda_i
   10..14 5-core charges c0..c4 (abacus with 5*ceil beads, runner = beta mod 5)
   15..19 5-quotient sizes |Q0|..|Q4|  20 sum lambda_i^2 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define NS 21
static int n, lam[200], K, sidx[32], smod[32], NL=0, LC[8][NS]; static uint32_t *H; static long long cnt=0;
#ifndef MODV
#define MODV 125
#endif
static int md(long v){ v%=MODV; if(v<0)v+=MODV; return (int)v; }
static void leaf(int l){
  int X[NS]; int l1=lam[0];
  X[0]=md(l1-l);
  int om=0; for(int i=l-1;i>=0&&lam[i]==1;i--) om++;
  if(om==0) X[1]=md(l1); else { int mu=0; for(int i=0;i<l;i++) if(lam[i]>om) mu++; X[1]=md(mu-om); }
  X[2]=md(l); X[3]=md(l1);
  int d=0; while(d<l && lam[d]>=d+1) d++; X[4]=md(d);
  X[5]=om;
  int dist=1; for(int i=1;i<l;i++) if(lam[i]!=lam[i-1]) dist++; X[6]=md(dist);
  long bg=0, odd=0, nl=0, sq=0; for(int i=0;i<l;i++){ if(lam[i]&1){ odd++; bg += (i%2==0)?1:-1;} nl += (long)i*lam[i]; sq += (long)lam[i]*lam[i]; }
  X[7]=md(bg); X[8]=md(odd); X[9]=md(nl); X[20]=md(sq);
  int B=((l+4)/5)*5; if(B==0)B=5;
  int cnt5[5]={0,0,0,0,0}; long q[5]={0,0,0,0,0};
  /* beads beta_i = lam_i - i + B, i=1..B ; process ascending order (i from B down to 1) */
  for(int i=B;i>=1;i--){ int li = (i<=l)?lam[i-1]:0; int beta = li - i + B; int r=beta%5, lev=beta/5;
     q[r] += lev - cnt5[r]; cnt5[r]++; }
  for(int r=0;r<5;r++){ X[10+r]=md(cnt5[r]-B/5); X[15+r]=md(q[r]); }
  long idx=0; for(int k=0;k<K;k++){ int v; if(sidx[k]>=100){ long t=0; for(int j=0;j<NS;j++) t+= (long)LC[sidx[k]-100][j]*X[j]; v=md(t);} else v=X[sidx[k]]; idx = idx*smod[k] + (v%smod[k]); }
  H[idx]++; cnt++;
}
static void rec(int rem, int maxp, int l){
  if(rem==0){ leaf(l); return; }
  int m = rem<maxp?rem:maxp;
  for(int p=m;p>=1;p--){ lam[l]=p; rec(rem-p,p,l+1); }
}
int main(int argc, char**argv){
  n=atoi(argv[1]); char*out=argv[2]; char*ls=strdup(argv[3]); char*ss=strdup(argv[4]);
  K=0; for(char*t=strtok(ss,",");t;t=strtok(NULL,",")){ sscanf(t,"%d:%d",&sidx[K],&smod[K]); K++; }
  long sz=1; for(int k=0;k<K;k++) sz*=smod[k];
  if(argc>5){ char*cs=strdup(argv[5]); char*sv; for(char*t=strtok_r(cs,";",&sv);t;t=strtok_r(NULL,";",&sv)){ char*sv2; int j=0; for(char*u=strtok_r(t,",",&sv2);u;u=strtok_r(NULL,",",&sv2)) LC[NL][j++]=atoi(u); NL++; } }
  H=calloc(sz,sizeof(uint32_t));
  for(char*t=strtok(ls,",");t;t=strtok(NULL,",")){ int l1=atoi(t); if(l1<1||l1>n) continue; lam[0]=l1; rec(n-l1,l1,1); }
  FILE*f=fopen(out,"wb"); fwrite(H,sizeof(uint32_t),sz,f); fclose(f);
  fprintf(stderr,"done %lld partitions\n",cnt); return 0;
}
