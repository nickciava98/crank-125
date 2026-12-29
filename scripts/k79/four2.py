"""Riga 7: quali dei quattro Π(p,λ) sopravvivono a ω^α primitiva? Stampa la norma di ogni Π e delle combinazioni."""
import cmath, sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 80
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
nrm=lambda s: max(abs(x) for x in s)
for alpha in (1,2):
    w=cmath.exp(2j*cmath.pi*alpha/5)
    for r in range(5):
        P={}
        for p in (0,1):
            for lam in (1,1j):
                P[(p,lam)]=mul(mul(T(p,lam,2,1),T(p,lam*w,None,5)),mul(T(p,lam,(3-2*r)%5,1),T(p,lam,r,1)))
        a,b,c,d=P[(0,1)],P[(0,1j)],P[(1,1)],P[(1,1j)]
        comb=lambda *xs: [sum(t) for t in zip(*xs)]
        neg=lambda s:[-x for x in s]
        print(f'α={alpha} r={r}: |Π01|={nrm(a):.1e} |Π0i|={nrm(b):.1e} |Π11|={nrm(c):.1e} |Π1i|={nrm(d):.1e} '
              f'|Π01+Π0i|={nrm(comb(a,b)):.1e} |Π01+Π11|={nrm(comb(a,c)):.1e} |Π0i+Π11|={nrm(comb(b,c)):.1e} '
              f'|Π01+Π0i+Π11|={nrm(comb(a,b,c)):.1e} |Π11−Π1i|={nrm(comb(c,neg(d))):.1e} |Π01−Π1i|={nrm(comb(a,neg(d))):.1e}')
