# V5: abacus data, model check (n<=49 brute force), mod-5 survivors exact, files for the C mod-25 step
import numpy as np, sys, itertools
from collections import Counter
n=int(sys.argv[1]); K=n//5
def parts(n, mx=None):
    if mx is None: mx=n
    if n==0: yield []; return
    for k in range(min(n,mx),0,-1):
        for r in parts(n-k,k): yield [k]+r
def abacus(lam):
    l=len(lam); B=5*((l+4)//5) if l>0 else 5
    beta=[(lam[i-1] if i<=l else 0)-i+B for i in range(1,B+1)]
    c=[]; m=[]
    for r in range(5):
        lev=sorted(b//5 for b in beta if b%5==r)
        c.append(len(lev)-B//5)
        m.append(sum(lv-k for k,lv in enumerate(lev)))
    return tuple(c),tuple(m)
def csize(c): return (5*sum(x*x for x in c))//2+sum(r*x for r,x in enumerate(c))
# partition numbers
pp=[1]+[0]*(n+1)
for k in range(1,n+2):
    for i in range(k,n+2): pp[i]+=pp[i-k]
# cores by charge
R=int((2*n/5)**.5)+3
cores=[]
for c in itertools.product(range(-R,R+1),repeat=4):
    c=(-sum(c),)+c; s=csize(c)
    if s<=n and (n-s)%5==0: cores.append((c,(n-s)//5))
# model histogram of (c,m)
if n<=49:
    hist=Counter()
    for lam in parts(n):
        c,m=abacus(lam); assert csize(c)+5*sum(m)==n; hist[(c,m)]+=1
    model=Counter()
    for c,k in cores:
        for m in itertools.product(range(k+1),repeat=5):
            if sum(m)==k: model[(c,m)]+=pp[m[0]]*pp[m[1]]*pp[m[2]]*pp[m[3]]*pp[m[4]]
    print(f"n={n}: brute-force (c,m) histogram == core x prod p(m_r) model: {hist==model}  (#partitions {sum(hist.values())})")
    # brute force mod 5 over all a (a0=0) and all b in F_5^5, from the direct histogram
    keys=list(hist); W=np.array([hist[k] for k in keys]); C=np.array([k[0] for k in keys]); Mv=np.array([k[1] for k in keys])
    A=np.array([(0,)+a for a in itertools.product(range(5),repeat=4)]); Bv=np.array(list(itertools.product(range(5),repeat=5)))
    ac=(A@C.T)%5; bm=(Bv@Mv.T)%5
    good=set(); bad_sym=0
    for i in range(len(A)):
        s=(ac[i][None,:]+bm)%5
        cnts=np.stack([((s==r)*W).sum(1) for r in range(5)],1)
        eq=(cnts==cnts[:,:1]).all(1)
        cl={}
        for j in range(len(Bv)):
            key=tuple(sorted(Bv[j])); cl.setdefault(key,set()).add(bool(eq[j]))
        bad_sym+=sum(1 for v in cl.values() if len(v)>1)
        good|={(tuple(A[i][1:]),k) for k,v in cl.items() if True in v}
    print(f"n={n}: brute-force mod 5 classes (a, multiset b) equidistributed = {len(good)}; classes not permutation-invariant = {bad_sym}")
# exact mod-5 via model
ppa=np.array(pp[:K+1],dtype=object)
def Bdist(b,M):
    # poly in x (deg<=K) with coeffs in Z[Z/M]: prod_r sum_m p(m) x^m y^{b_r m}
    poly=np.zeros((K+1,M),dtype=np.int64); poly[0,0]=1
    for br in b:
        f=np.zeros((K+1,M),dtype=np.int64)
        for m in range(K+1): f[m,(br*m)%M]+=pp[m]
        new=np.zeros_like(poly)
        for i in range(K+1):
            for j in range(K+1-i):
                for r in range(M):
                    if poly[i,r]: new[i+j]+=poly[i,r]*np.roll(f[j],r)
        poly=new
    return poly
def Adist(a,M):
    A=np.zeros((K+1,M),dtype=np.int64)
    for c,k in cores: A[k,sum(x*y for x,y in zip(a,c))%M]+=1
    return A
As=list(itertools.product(range(5),repeat=4)); Bs=list(itertools.combinations_with_replacement(range(5),5))
AA=np.array([Adist((0,)+a,5) for a in As]); BB=np.array([Bdist(b,5) for b in Bs])
D=np.zeros((len(As),len(Bs),5),dtype=np.int64)
for r1 in range(5):
    for r2 in range(5):
        D[:,:,(r1+r2)%5]+=AA[:,:,r1]@BB[:,:,r2].T
assert (D.sum(2)==pp[n]).all()
eq=(D==D[:,:,:1]).all(2)
surv=[(As[i],Bs[j]) for i,j in zip(*np.nonzero(eq))]
print(f"n={n}: p(n)={pp[n]} #cores={len(cores)}; mod 5 classes (a, multiset b) equidistributed (model) = {len(surv)}")
with open(f"v5_{n}_cores.txt","w") as f:
    f.write(f"{n} {K} {len(cores)}\n"); f.write(" ".join(map(str,pp[:K+1]))+"\n")
    for c,k in cores: f.write(" ".join(map(str,c))+f" {k}\n")
with open(f"v5_{n}_surv.txt","w") as f:
    for a,b in surv: f.write(" ".join(map(str,a+b))+"\n")
