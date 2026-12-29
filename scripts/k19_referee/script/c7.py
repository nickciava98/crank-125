# independent check of Theorem A (s = 3) at n = 124: all 3^6 transition tables (no canonical form, no coboundary,
# no shift, no Galois), all a in (Z/5)^6, all f in (Z/5)^3; sum over E_124 of g^stat in F_P, g of order 5.
import numpy as np, itertools, time, sys
P=1000001501; h=2
while pow(h,(P-1)//5,P)==1: h+=1
g=pow(h,(P-1)//5,P); G=np.array([pow(g,k,P) for k in range(5)],dtype=np.int64)
S=3; N=int(sys.argv[1]) if len(sys.argv)>1 else 124
A=np.array(list(itertools.product(range(5),repeat=2*S)),dtype=np.int64)   # (15625, 6); a[2q+x-1]
NA=len(A)
def sums(dl):
    T=np.zeros((N+1,S,NA),dtype=np.int64); T[0,0]=1
    for m in range(N):
        for q in range(S):
            v=T[m,q]
            if not v.any(): continue
            r1,r2=dl[2*q],dl[2*q+1]
            T[m+1,r1]=(T[m+1,r1]+v*G[A[:,2*q]])%P
            if m+2<=N: T[m+2,r2]=(T[m+2,r2]+v*G[A[:,2*q+1]])%P
    O=np.zeros((N+1,S,NA),dtype=np.int64)
    q=0; w=np.zeros(NA,dtype=np.int64)
    for m in range(N+1):
        O[m,q]=(O[m,q]+G[w])%P; w=(w+A[:,2*q])%5; q=dl[2*q]
    for t in range(0,N-1):
        L=t+2
        # block 2 1^t from each state: end state and weight vector
        ends=[];wts=[]
        for q0 in range(S):
            q=dl[2*q0+1]; w=A[:,2*q0+1].copy()
            for _ in range(t): w=(w+A[:,2*q])%5; q=dl[2*q]
            ends.append(q); wts.append(G[w])
        for m in range(0,N-L+1):
            for q0 in range(S):
                v=O[m,q0]
                if not v.any(): continue
                O[m+L,ends[q0]]=(O[m+L,ends[q0]]+v*wts[q0])%P
    return (T[N]-O[N])%P
t0=time.time(); zeros=0; tabs=0
F=np.array(list(itertools.product(range(5),repeat=S)),dtype=np.int64)
for dl in itertools.product(range(S),repeat=2*S):
    D=sums(dl)                                    # (S, NA)
    tot=np.zeros((len(F),NA),dtype=np.int64)
    for q in range(S): tot=(tot+G[F[:,q]][:,None]*D[q][None,:])%P
    z=int((tot==0).sum()); zeros+=z; tabs+=1
    if z: print("table",dl,"zeros",z,flush=True)
print(f"n={N} s={S}: tables {tabs}, raw (a,f) {tabs*NA*len(F)}, zeros in F_P {zeros}  [{time.time()-t0:.0f}s]")
