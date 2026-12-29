/* Enumerate partitions of n; X=(crank,len,lam1,durfee,omega,distinct,BG,odd,nlam,sumsq).
   usage: v2enum n out_hist5 [linesfile out_prefix]
   hist5[x], x = sum (X_i mod 5) 5^i, uint32.
   For each line L (10 ints) : H[u1*5^10 + x], u1 = floor((L.X mod 25)/5). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define S10 9765625
static int n, P[200];
static uint32_t *hist;
static int nl=0; static int L[16][10]; static uint32_t *H[16];
static int pw[10];
static long long cnt=0;
static inline int md(int v,int m){v%=m; return v<0?v+m:v;}
static void emit(int d,int s,int durf,int dist,int bg,int odd,int nlam,int sumsq){
  int w=n-s; int X[10];
  int lam1 = d? P[1]:1;
  int crank;
  if(w==0) crank=lam1; else { int lo=0,hi=d; /* largest i with P[i]>w */
    while(lo<hi){int mid=(lo+hi+1)/2; if(P[mid]>w) lo=mid; else hi=mid-1;}
    crank=lo-w; }
  X[0]=crank; X[1]=d+w; X[2]=lam1; X[3]=d?durf:1; X[4]=w; X[5]=dist+(w>0);
  X[6]=bg + ((w&1)? ((d&1)?-1:1):0); X[7]=odd+w; X[8]=nlam + w*d + w*(w-1)/2; X[9]=sumsq+w;
  int x=0; for(int i=0;i<10;i++) x+=md(X[i],5)*pw[i];
  hist[x]++; cnt++;
  for(int j=0;j<nl;j++){ int u=0; for(int i=0;i<10;i++) u+=L[j][i]*X[i]; u=md(u,25)/5; H[j][(size_t)u*S10+x]++; }
}
static void rec(int d,int s,int durf,int dist,int bg,int odd,int nlam,int sumsq){
  emit(d,s,durf,dist,bg,odd,nlam,sumsq);
  int mx = d? P[d]: n; if(mx>n-s) mx=n-s;
  for(int k=mx;k>=2;k--){
    int i=d+1; P[i]=k;
    rec(i,s+k,durf+(k>=i),dist+(d==0||k!=P[d]),bg+((k&1)?((i&1)?1:-1):0),odd+(k&1),nlam+(i-1)*k,sumsq+k*k);
  }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); pw[0]=1; for(int i=1;i<10;i++) pw[i]=pw[i-1]*5;
  hist=calloc(S10,4);
  if(argc>4){ FILE*f=fopen(argv[3],"r"); while(nl<16){ int ok=1; for(int i=0;i<10;i++) if(fscanf(f,"%d",&L[nl][i])!=1){ok=0;break;} if(!ok)break; H[nl]=calloc((size_t)5*S10,4); nl++; } fclose(f); }
  rec(0,0,0,0,0,0,0,0);
  fprintf(stderr,"n=%d count=%lld lines=%d\n",n,cnt,nl);
  FILE*o=fopen(argv[2],"wb"); fwrite(hist,4,S10,o); fclose(o);
  for(int j=0;j<nl;j++){ char nm[1024]; snprintf(nm,1024,"%s_%d.bin",argv[4],j); o=fopen(nm,"wb"); fwrite(H[j],4,(size_t)5*S10,o); fclose(o);}
  return 0;
}
