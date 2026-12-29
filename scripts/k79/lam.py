"""Riga 7: forme prodotto delle serie di Lambert f1 = Σ_k (δ1−δ4)(k mod 5) q^k/(1−q^k), f2 = idem con δ2−δ3."""
from fractions import Fraction
L=120
def lam(r1,r2):
    f=[0]*(L+1)
    for k in range(1,L+1):
        s = 1 if k%5==r1 else (-1 if k%5==r2 else 0)
        if s:
            for m in range(k,L+1,k): f[m]+=s
    return f
def eta_exps(f):
    # f = q^v * c * prod (1-q^n)^{-a_n}? return a_n with f/(c q^v) = prod (1-q^n)^{e_n}
    v=next(i for i,x in enumerate(f) if x); c=f[v]; g=[Fraction(x,c) for x in f[v:]]; Lf=len(g); out=[]
    for n in range(1,Lf):
        e=-g[n]   # (1-q^n)^e contributes -e q^n
        out.append(e)
        # divide g by (1-q^n)^e
        ser=[Fraction(0)]*Lf; ser[0]=Fraction(1); b=Fraction(1); k=1
        while n*k<Lf:
            b=b*(-e-k+1)/k; ser[n*k]=b*(-1)**k; k+=1   # (1-q^n)^{-e}
        g=[sum(g[i]*ser[m-i] for i in range(m+1)) for m in range(Lf)]
    return v,c,out
for nm,(a,b) in (('f1',(1,4)),('f2',(2,3))):
    v,c,e=eta_exps(lam(a,b))
    print(nm,'q^',v,'c',c,'esponenti e_n (n=1..):',[str(x) for x in e[:40]])
