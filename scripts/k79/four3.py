"""Riga 7: confronta i quattro Π(p,λ) con il membro destro del Lemma A, D_r = c_{α,r} q^{8(r+1)/8} E(x⁵)³G^{1−r}H^{r−2}F(ω^α,x),
x = q⁵ (serie in y = q^{1/8}). Stampa, per ogni Π e per le coppie, se è proporzionale a D_r (rapporto costante)."""
import cmath, sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 50
M=8*(N+1)
def T(p,mu,a,coef):
    s=[0j]*(M+1); X=int((M/coef)**0.5)+3
    for x in range(-X,X+1):
        if (x-p)%2 or (a is not None and (x-a)%5): continue
        e=coef*x*x
        if e<=M: s[e]+=mu**x
    return s
def mul(a,b):
    out=[0j]*(M+1)
    ia=[i for i,v in enumerate(a) if abs(v)>1e-12]; ib=[i for i,v in enumerate(b) if abs(v)>1e-12]
    for i in ia:
        for j in ib:
            if i+j<=M: out[i+j]+=a[i]*b[j]
    return out
def prodser(fac):   # fac: list of (step n in y-units, coefficient mu, exponent e): ∏ (1 − mu y^n)^e
    s=[0j]*(M+1); s[0]=1
    for n,mu,e in fac:
        if e>0:
            for _ in range(e):
                for t in range(M,n-1,-1): s[t]-=mu*s[t-n]
        else:
            for _ in range(-e):
                for t in range(n,M+1): s[t]+=mu*s[t-n]
    return s
def RHS(alpha,r):
    z=cmath.exp(2j*cmath.pi*alpha/5); X=40   # x = q^5 = y^40
    c=[1,z**-1,1+z,-(1+z**-1)][r]
    fac=[]
    for n in range(1,M//X+2):
        k=n*X
        fac.append((5*k,1,3))                       # E(x^5)^3
        if n%5 in (1,4): fac.append((k,1,-(1-r)))   # G(x)^{1-r} = ∏ (1−x^n)^{-(1-r)} n≡±1
        if n%5 in (2,3): fac.append((k,1,-(r-2)))   # H(x)^{r-2}
        fac.append((k,1,1)); fac.append((k,z,-1)); fac.append((k,1/z,-1))   # F(z,x)
    fac=[f for f in fac if f[2]!=0]
    s=prodser(fac)
    sh=8*(r+1)
    return [0j]*sh+[c*v for v in s[:M+1-sh]]
def ratio(a,b):
    ia=[i for i,v in enumerate(b) if abs(v)>1e-9]
    if not ia: return None
    k=ia[0]; lam=a[k]/b[k]
    return lam if max(abs(x-lam*y) for x,y in zip(a,b))<1e-7 else None
for alpha in (1,2):
    w=cmath.exp(2j*cmath.pi*alpha/5)
    for r in range(4):
        P={}
        for p in (0,1):
            for lam in (1,1j):
                P[(p,lam)]=mul(mul(T(p,lam,2,1),T(p,lam*w,None,5)),mul(T(p,lam,(3-2*r)%5,1),T(p,lam,r,1)))
        D=RHS(alpha,r)
        tot=[0.5*(a+b+c-d) for a,b,c,d in zip(P[(0,1)],P[(0,1j)],P[(1,1)],P[(1,1j)])]
        out=[f'somma: {ratio(tot,D)}']
        names={(0,1):'Π01',(0,1j):'Π0i',(1,1):'Π11',(1,1j):'Π1i'}
        for k,v in P.items():
            out.append(f'{names[k]}: {ratio(v,D)}')
        e=[a+b for a,b in zip(P[(0,1)],P[(0,1j)])]; out.append(f'Π01+Π0i: {ratio(e,D)}')
        o=[c-d for c,d in zip(P[(1,1)],P[(1,1j)])]; out.append(f'Π11−Π1i: {ratio(o,D)}')
        print(f'α={alpha} r={r}: '+'; '.join(out))
