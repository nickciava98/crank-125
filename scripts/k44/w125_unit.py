# Isolated test of W125 (j>=1): direct enumeration of the 125-quotient (Q_rst) of small total size j.
# A depth-2 statistic puts coeff B_rs on |Q_rs| and b_r on |Q_r|.  The 125-quotient variable is (Q_rst),
# with |Q_rs| = |kappa_rs| + 5*sum_t|Q_rst|.  The piece living on the 125-quotient (kappa_* fixed = core) is
#   sum_rs (B_rs + 5 b_r) * (5 * sum_t|Q_rst|)   (mod 125).
# Claim: this sum over all (Q_rst) with sum_rst|Q_rst| = j equals W125(j, B, b).
import sys, random, itertools
from collections import defaultdict
import decomp_tower as DT
from decomp_tower import Cyc

def pcount(N):
    p=[1]+[0]*N
    for k in range(1,N+1):
        for i in range(k,N+1): p[i]+=p[i-k]
    return p

def partitions_of(n):
    def gen(n,mx):
        if n==0:
            yield (); return
        for k in range(min(n,mx),0,-1):
            for rest in gen(n-k,k): yield (k,)+rest
    yield from gen(n,n)

def W125_direct(j, B, b, N=125):
    # enumerate assignments of sizes to the 125 cells (r,s,t) summing to j, each cell weighted by p(size)
    # exponent: sum over cells (r,s,t) of 5*(B[5r+s]+5 b_r) * size_cell
    cells=[(r,s,t) for r in range(5) for s in range(5) for t in range(5)]
    p=pcount(j)
    # DP over cells: dict total->Cyc
    D={0:Cyc.mono(N,0)}
    for (r,s,t) in cells:
        coef=5*(B[5*r+s]+5*b[r])
        ND=defaultdict(lambda:Cyc(N))
        for u,val in D.items():
            for m in range(j-u+1):
                if p[m]:
                    ND[u+m]=ND[u+m].add(val.mul(Cyc.mono(N,coef*m,p[m])))
        D=dict(ND)
    return D.get(j,Cyc(N))

if __name__=="__main__":
    rng=random.Random(7)
    allok=True
    for trial in range(6):
        B=[rng.randrange(125) for _ in range(25)]
        b=[rng.randrange(125) for _ in range(5)]
        for j in [1,2,3]:
            a=DT.W125(j,125,B,b)
            c=W125_direct(j,B,b)
            ok=a.eq(c); allok&=ok
            print(f"trial {trial} j={j}: {'OK' if ok else 'MISMATCH'}")
    print("W125 unit:", "ALL OK" if allok else "FAIL")
