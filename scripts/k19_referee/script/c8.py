# Is the 25-core charge vector (mod 5) an affine function of the depth-2 coordinates of ramo-F §2d?
import sys
def parts(n, m=None):
    if m is None: m=n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def beta(lam,B): return [ (lam[i] if i<len(lam) else 0) - (i+1) + B for i in range(B)]
def from_beta(bs):
    bs=sorted(bs,reverse=True); k=len(bs)
    return tuple(x for x in (bs[j]-(k-1-j) for j in range(k)) if x>0)
def abacus(lam,t):
    B=t*((len(lam)+t-1)//t + 1)
    bs=beta(lam,B); runs=[[] for _ in range(t)]
    for b in bs: runs[b%t].append(b//t)
    charge=[len(runs[r])-B//t for r in range(t)]
    quot=[from_beta(runs[r]) for r in range(t)]
    return charge,quot
def size(l): return sum(l)
def coords(lam):
    c,Q=abacus(lam,5)
    v=[x%5 for x in c[:4]]
    for r in range(5):
        v.append(size(Q[r])%5)
        cr,Qr=abacus(Q[r],5)
        v+= [x%5 for x in cr[:4]]
        v+= [size(Qr[s])%5 for s in range(5)]
    return v
def core25(lam):
    B=25*((len(lam)+24)//25+1); bs=beta(lam,B)
    cnt=[0]*25
    for b in bs: cnt[b%25]+=1
    return [(x-B//25)%5 for x in cnt]
def rank5(rows):
    rows=[r[:] for r in rows]; rk=0; ncol=len(rows[0]) if rows else 0
    piv=[]
    for col in range(ncol):
        pr=None
        for i in range(rk,len(rows)):
            if rows[i][col]%5: pr=i;break
        if pr is None: continue
        rows[rk],rows[pr]=rows[pr],rows[rk]
        inv=pow(rows[rk][col],3,5)
        rows[rk]=[(x*inv)%5 for x in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][col]%5:
                f=rows[i][col]; rows[i]=[(a-f*b)%5 for a,b in zip(rows[i],rows[rk])]
        rk+=1
    return rk
for n in map(int,sys.argv[1:]):
    P=list(parts(n)); X=[[1]+coords(l) for l in P]; Y=[core25(l) for l in P]
    # column space test: rank of X^T vs [X|y]^T computed on the transposed system (columns = features)
    XT=[list(col) for col in zip(*X)]
    r0=rank5(XT)
    bad=[s for s in range(25) if rank5(XT+[[y[s] for y in Y]])>r0]
    print(f"n={n}: {len(P)} partitions, rank of depth-2 affine span mod 5 = {r0}; 25-core charges d_s NOT in span: {bad}")
