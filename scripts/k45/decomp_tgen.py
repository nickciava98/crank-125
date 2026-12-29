# k45 - Row 6: the decomposition tower for a general prime t (extends D25/D125, k44, to 7^b, 11^c).
# A depth-2 Z/t^a-linear core/quotient statistic on lambda |- n (via the iterated t-abacus) has its character
# sum factorized through the t^a-core:  sum_{lambda} zeta^{s_theta} = sum_j G_j * W_j,  with the quotient-size
# twist  B_rs -> B_rs + t*b_r  at level t^2 (analog of B_rs -> B_rs + 5 b_r for t=5).  Same proof as k44.
# Verified EXACTLY in Z[zeta_{t^2}] against direct enumeration at small n.

import sys, random
from collections import defaultdict

def partitions(n):
    def gen(n, mx):
        if n == 0:
            yield (); return
        for k in range(min(n, mx), 0, -1):
            for rest in gen(n-k, k): yield (k,) + rest
    yield from gen(n, n)

def beta_set(lam, N):
    lam = list(lam) + [0]*(N-len(lam))
    return [lam[i] + (N-1-i) for i in range(N)]

def t_decomp(lam, N, t):
    B = beta_set(lam, N)
    runners = [[] for _ in range(t)]
    for b in B: runners[b % t].append(b // t)
    c = []; quo = []; base = N // t
    for r in range(t):
        pos = sorted(runners[r]); nb = len(pos)
        c.append(nb - base)
        q = []
        for i in range(nb):
            val = pos[nb-1-i] - (nb-1-i)
            if val > 0: q.append(val)
        quo.append(tuple(q))
    assert sum(c) == 0, c
    return tuple(c), [sum(q) for q in quo], quo

def iterated2(lam, t):
    L = len(lam); N = t * ((L + 2*t)//t + 2)
    c0, sizeQ, quo = t_decomp(lam, N, t)
    ckr = []; sizeQrs = []
    for r in range(t):
        cr, sizeqr, _ = t_decomp(quo[r], N, t)
        ckr.append(cr); sizeQrs.extend(sizeqr)
    return dict(ckappa=c0, ckr=tuple(ckr), sizeQ=sizeQ, sizeQrs=sizeQrs)

# exact Z[zeta_{t^2}] : Phi_{t^2}(x) = sum_{i=0}^{t-1} x^{i t}, degree t(t-1); basis {zeta^0..zeta^{t(t-1)-1}}
class Cyc:
    __slots__ = ('N','t','d','v')
    def __init__(self, t):
        self.t = t; self.N = t*t; self.d = self.N - t*(t-1)   # = t ; reduce block size
        self.v = [0]*(t*t)
    @staticmethod
    def mono(t, k, cnt=1):
        z = Cyc(t); z.v[k % (t*t)] += cnt; return z
    def add(self, o):
        r = Cyc(self.t); r.v = [self.v[i]+o.v[i] for i in range(self.N)]; return r
    def mul(self, o):
        N=self.N; out=[0]*N
        for i in range(N):
            a=self.v[i]
            if a:
                ov=o.v
                for k in range(N):
                    b=ov[k]
                    if b: out[(i+k)%N]+=a*b
        r=Cyc(self.t); r.v=out; return r
    def basis(self):
        # Phi_{t^2}: zeta^{t(t-1)+r} = -(zeta^r+zeta^{t+r}+...+zeta^{t(t-2)+r}), r=0..t-1
        t=self.t; N=self.N; top=t*(t-1); v=self.v[:]
        for p in range(N-1, top-1, -1):
            c=v[p]
            if c:
                r=p-top; v[p]=0
                for i in range(t-1): v[i*t+r]-=c
        return tuple(v[:top])
    def eq(self, o): return self.basis()==o.basis()

def tcores(n, t):
    # t-cores c in Z^t, sum c = 0, size = (t*sum c^2 + 2*sum i*c_i)/2 in [0,n].
    # DFS over c_0..c_{t-2}, c_{t-1} forced = -ssum. Prune on partial sum-of-squares via a cap M s.t.
    # size >= (t/2)*sumsq - (t-1)*sqrt(t*sumsq) (Cauchy-Schwarz on sum i*c_i). Solve for M = max sumsq with
    # (t/2)M - (t-1)*sqrt(t*M) <= n.
    import math
    M = 0
    while (t/2.0)*(M+1) - (t-1)*math.sqrt(t*(M+1)) <= n:
        M += 1
    M += 2  # slack; exact size filter at leaf
    R = int(math.sqrt(M)) + 1
    out=[]; cur=[0]*t
    def rec(idx, ssum, sq):
        if sq > M: return
        if idx==t-1:
            c0=-ssum
            if c0*c0 + sq > M: return
            cur[idx]=c0; c=tuple(cur)
            sz=(t*sum(x*x for x in c)+2*sum(r*x for r,x in enumerate(c)))//2
            if 0<=sz<=n: out.append((c,sz))
            return
        for v in range(-R,R+1):
            if sq+v*v<=M:
                cur[idx]=v
                rec(idx+1, ssum+v, sq+v*v)
    rec(0,0,0)
    return out

def core_size(c, t):
    return (t*sum(x*x for x in c)+2*sum(r*x for r,x in enumerate(c)))//2

def pcount(N):
    p=[1]+[0]*N
    for k in range(1,N+1):
        for i in range(k,N+1): p[i]+=p[i-k]
    return p

def Gt(m, t, A0, Ar, b, cores):
    maxt=m//t
    Fr=[]
    for r in range(t):
        F=defaultdict(lambda:Cyc(t))
        for c,sz in cores:
            if sz<=maxt:
                e=sum(Ar[r][i]*c[i] for i in range(t))+b[r]*sz
                F[sz]=F[sz].add(Cyc.mono(t,e))
        Fr.append(F)
    K=defaultdict(lambda:Cyc(t))
    for c,sz in cores:
        if sz<=m:
            e=sum(A0[i]*c[i] for i in range(t))
            K[sz]=K[sz].add(Cyc.mono(t,e))
    D={0:Cyc.mono(t,0)}
    for r in range(t):
        ND=defaultdict(lambda:Cyc(t))
        for u,val in D.items():
            for tt,fv in Fr[r].items():
                if u+tt<=maxt: ND[u+tt]=ND[u+tt].add(val.mul(fv))
        D=dict(ND)
    out=Cyc(t)
    for u,dval in D.items():
        sk=m-t*u
        if sk in K: out=out.add(dval.mul(K[sk]))
    return out

def Wt(j, t, Brs, b):
    p=pcount(j)
    D=[Cyc(t) for _ in range(j+1)]; D[0]=Cyc.mono(t,0)
    for r in range(t):
        for s in range(t):
            coef=Brs[t*r+s]+t*b[r]
            ND=[Cyc(t) for _ in range(j+1)]
            for u in range(j+1):
                if all(x==0 for x in D[u].v): continue
                for m in range(j-u+1):
                    if p[m]: ND[u+m]=ND[u+m].add(D[u].mul(Cyc.mono(t,coef*m,p[m])))
            D=ND
    return D[j]

def run(t, n, trials, seed):
    N=t*t; rng=random.Random(seed*1000+N)
    data=[iterated2(lam,t) for lam in partitions(n)]
    for it in data[:200]:
        for r in range(t):
            assert it['sizeQ'][r]==core_size(it['ckr'][r],t)+t*sum(it['sizeQrs'][t*r+s] for s in range(t))
    cores=tcores(n,t); J=n//(t*t)
    okall=True
    for tr in range(trials):
        A0=[rng.randrange(N) for _ in range(t)]
        Ar=[[rng.randrange(N) for _ in range(t)] for _ in range(t)]
        b=[rng.randrange(N) for _ in range(t)]
        Brs=[rng.randrange(N) for _ in range(t*t)]
        lhs=Cyc(t)
        for it in data:
            s=sum(A0[i]*it['ckappa'][i] for i in range(t))
            for r in range(t):
                s+=sum(Ar[r][i]*it['ckr'][r][i] for i in range(t))+b[r]*it['sizeQ'][r]
            for rs in range(t*t): s+=Brs[rs]*it['sizeQrs'][rs]
            lhs=lhs.add(Cyc.mono(t,s))
        rhs=Cyc(t)
        for j in range(J+1):
            m=n-t*t*j
            if m<0: continue
            rhs=rhs.add(Gt(m,t,A0,Ar,b,cores).mul(Wt(j,t,Brs,b)))
        ok=lhs.eq(rhs); okall&=ok
        print(f"  t={t} level {N} n={n} trial {tr}: {'OK' if ok else 'MISMATCH'}")
        if not ok:
            print("   lhs", lhs.basis()[:10]); print("   rhs", rhs.basis()[:10])
    print(f"t={t} n={n}: {'ALL OK' if okall else 'FAIL'} (J={J}, #part={len(data)}, #cores={len(cores)})")
    return okall

if __name__=="__main__":
    t=int(sys.argv[1]) if len(sys.argv)>1 else 7
    ns=[int(x) for x in sys.argv[2:]] or ([24,30,49] if t==7 else [20,24,30])
    allok=True
    for n in ns: allok&=run(t,n,trials=3,seed=n)
    print("OVERALL:", "ALL OK" if allok else "FAIL")
