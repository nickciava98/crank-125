# usage: v2an.py lines n hist5.bin out_lines.txt   |  v2an.py lift n hist5.bin lines.txt prefix
import numpy as np, sys, itertools
NAMES=["crank","len","lam1","durfee","omega","distinct","BG","odd","nlam","sumsq"]
P=1000000021  # check prime, P%5==1
def isprime(m): return m>1 and all(m%q for q in range(2,int(m**.5)+1))
def root(P,order):
    for g in range(2,P):
        w=pow(g,(P-1)//order,P)
        if all(pow(w,order//q,P)!=1 for q in set(f for f in range(2,order+1) if order%f==0 and isprime(f))): return w
PS=[p for p in range(10**9,10**9+2000) if p%5==1 and isprime(p)][:2]
def dft(h,P):  # h: array shape (5,)*10 indexed [x0..x9]; returns hat[a0..a9] mod P
    w=root(P,5); W=np.array([[pow(w,i*j,P) for j in range(5)] for i in range(5)],dtype=np.int64)
    a=h%P
    for ax in range(10):
        a=np.moveaxis(a,ax,0)
        b=np.zeros_like(a)
        for i in range(5):
            s=np.zeros(a.shape[1:],np.int64)
            for j in range(5): s=(s+W[i,j]*a[j])%P
            b[i]=s
        a=np.moveaxis(b,0,ax)
    return a
def load(fn,k=1):
    h=np.fromfile(fn,np.uint32).astype(np.int64)
    return h.reshape([k]+[5]*10).transpose([0]+list(range(10,0,-1)))  # [u, x0..x9]
def dots(a):  # a.x mod 5 over the grid [x0..x9]
    g=np.zeros([5]*10,np.int64)
    for i in range(10):
        sh=[1]*10; sh[i]=5; g=g+a[i]*np.arange(5).reshape(sh)
    return g%5
mode=sys.argv[1]; n=int(sys.argv[2])
if mode=="lines":
    h=load(sys.argv[3])[0]; tot=h.sum()
    cand=None
    for P_ in PS:
        z=(dft(h,P_)==0); cand=z if cand is None else (cand&z)
    cand[(0,)*10]=False
    idx=np.argwhere(cand)
    exact=[]
    for a in idx:
        cnt=np.bincount(dots(a).ravel(),weights=None,minlength=5)
        c=[int(h[dots(a)==r].sum()) for r in range(5)]
        if len(set(c))==1: exact.append(tuple(int(v) for v in a))
    lines=sorted({min(tuple((k*v)%5 for v in a) for k in range(1,5)) for a in exact})
    # normalize: first nonzero coordinate = 1
    def norm(a):
        f=next(v for v in a if v); inv=pow(f,-1,5); return tuple((inv*v)%5 for v in a)
    lines=sorted({norm(a) for a in exact})
    print(f"n={n} p={tot} candidates_modP={len(idx)} exact_vectors={len(exact)} lines={len(lines)}")
    with open(sys.argv[4],"w") as f:
        for a in lines:
            f.write(" ".join(map(str,a))+"\n")
            print("  ", " + ".join((f"{v} " if v!=1 else "")+NAMES[i] for i,v in enumerate(a) if v))
else:
    h=load(sys.argv[3])[0]; tot=h.sum()
    lines=[tuple(map(int,l.split())) for l in open(sys.argv[4]) if l.strip()]
    for j,a in enumerate(lines):
        H=load(f"{sys.argv[5]}_{j}.bin",5)  # [u1, x...]
        assert H.sum()==tot
        g=dots(a)
        cand=None
        for P_ in PS:
            w=root(P_,5)
            hu=sum(H[u]*pow(w,u,P_) for u in range(5))%P_
            zz=np.ones([5]*10,bool)
            for u0 in range(5):
                zz&=(dft(np.where(g==u0,hu,0),P_)==0)
            cand=zz if cand is None else cand&zz
        bs=np.argwhere(cand)
        good=[]
        for b in bs:
            gb=dots(b)
            cnt=[0]*25
            for u0 in range(5):
                for u1 in range(5):
                    t=(u1+gb)%5
                    m=(g==u0)
                    for tt in range(5): cnt[u0+5*tt]+=int(H[u1][m&(t==tt)].sum())
            if len(set(cnt))==1: good.append(tuple(b))
        print(f"n={n} line {a}: b candidates mod P={len(bs)}, exact equidistributed mod 25 lifts={len(good)}")
