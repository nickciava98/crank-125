/* Enumerate 5-cores via abacus charges (n_0..n_4), sum 0, |n_r|<=R; build partition directly, compute size and
   GKS crank by content counting. Output: for each size m <= MAXM, counts per crank class. */
#include <stdio.h>
#include <stdlib.h>
#define R 17
#define L 24
#define MAXM 600
static long long tab[MAXM+1][5];
int main(void){
  int nr[5];
  for(nr[0]=-R;nr[0]<=R;nr[0]++) for(nr[1]=-R;nr[1]<=R;nr[1]++) for(nr[2]=-R;nr[2]<=R;nr[2]++) for(nr[3]=-R;nr[3]<=R;nr[3]++){
    nr[4]=-(nr[0]+nr[1]+nr[2]+nr[3]); if(nr[4]<-R||nr[4]>R) continue;
    static char occ[5*(L+R)+5]; int top=5*(L+R)+5; for(int i=0;i<top;i++) occ[i]=0;
    for(int r=0;r<5;r++) for(int p=0;p<L+nr[r];p++) occ[5*p+r]=1;
    int B=5*L; /* total beads */
    int i=0; long size=0; long rc[5]={0};
    for(int pos=top-1;pos>=0;pos--) if(occ[pos]){ i++; int v=pos-(B-i); if(v<0){fprintf(stderr,"neg\n");return 1;}
        size+=v; for(int j=1;j<=v;j++){ rc[((j-i)%5+5)%5]++; } if(size>MAXM) break; }
    if(size>MAXM) continue;
    long c=rc[1]+2*rc[2]-2*rc[3]-rc[4]; c=((c%5)+5)%5;
    tab[size][c]++;
  }
  for(int m=0;m<=MAXM;m++) printf("%d %lld %lld %lld %lld %lld\n",m,tab[m][0],tab[m][1],tab[m][2],tab[m][3],tab[m][4]);
  return 0;
}
