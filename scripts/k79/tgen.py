"""Riga 7 (e 6): l'analogo del Lemma A per t primo. Componente r della serie dei t-nuclei pesata con ω_t^{αQ(c)},
Q(c) = Σ i² cᵢ: per ogni β cerca se A_{α,r}(x) / F(ω_t^β, x) = costante · (serie intera) e, se sì, se la serie intera
è un prodotto ∏(1-x^n)^{e_n} con e_n periodico mod t² (stampa e_n per n = 1..t²).  Uso: tgen.py t L α"""
import itertools, sys
from fractions import Fraction
t=int(sys.argv[1]); L=int(sys.argv[2]); alpha=int(sys.argv[3]) if len(sys.argv)>3 else 1
M=t*L+t-1
R=1
while (t/2)*(R-1)**2 <= M+60: R+=1
A=[[[0]*t for _ in range(L+1)] for r in range(t)]
for c in itertools.product(range(-R,R+1),repeat=t-1):
    cc=list(c)+[-sum(c)]
    s2=sum(x*x for x in cc)
    sz=(t*s2)//2+sum(i*cc[i] for i in range(t))
    if 0<=sz<=M: A[sz%t][sz//t][(alpha*sum(i*i*cc[i] for i in range(t)))%t]+=1
def mulw(x,y):
    z=[0]*t
    for i in range(t):
        if x[i]:
            for j in range(t): z[(i+j)%t]+=x[i]*y[j]
    return z
def mulfac(f,n,k,e):
    f=[v[:] for v in f]
    if e==1:
        for m in range(L,n-1,-1):
            src=f[m-n]; f[m]=[f[m][u]-src[(u-k)%t] for u in range(t)]
    else:
        for m in range(n,L+1):
            src=f[m-n]; f[m]=[f[m][u]+src[(u-k)%t] for u in range(t)]
    return f
def invF(b):  # 1/F(ω^b,x) = (ω^b x;x)(ω^{-b}x;x)/(x;x)
    f=[[1]+[0]*(t-1)]+[[0]*t for _ in range(L)]
    for n in range(1,L+1):
        f=mulfac(f,n,b%t,1); f=mulfac(f,n,(-b)%t,1); f=mulfac(f,n,0,-1)
    return f
def ser_mul(f,g):
    h=[[0]*t for _ in range(L+1)]
    for i in range(L+1):
        if any(f[i]):
            for j in range(L+1-i):
                if any(g[j]): h[i+j]=[h[i+j][u]+v for u,v in enumerate(mulw(f[i],g[j]))]
    return h
def rational_multiple(T):
    # T[m] = c · s_m with s_m ∈ ℚ ⇔ T[m] proporzionale a T[m0] in ℚ(ω): cerco s_m razionale con T[m] ≡ s_m T[m0] mod (1,..,1)
    m0=next((m for m in range(L+1) if any(T[m][u]!=T[m][0] for u in range(t))),None)
    if m0 is None: return None
    b=T[m0]; k=next(u for u in range(1,t) if b[u]-b[0]!=0)
    out=[]
    for m in range(L+1):
        x=T[m]; s=Fraction(x[k]-x[0], b[k]-b[0])
        if any(Fraction(x[u]-x[0])!=s*(b[u]-b[0]) for u in range(t)): return 'no'
        out.append(s)
    return m0,out
def eta_exps(f):
    v=next(i for i,x in enumerate(f) if x); c=f[v]; g=[x/c for x in f[v:]]; Lf=len(g); out=[]
    for n in range(1,Lf):
        e=-g[n]; out.append(e)
        ser=[Fraction(0)]*Lf; ser[0]=Fraction(1); bb=Fraction(1); k=1
        while n*k<Lf:
            bb=bb*(-e-k+1)/k; ser[n*k]=bb*(-1)**k; k+=1
        g=[sum(g[i]*ser[m-i] for i in range(m+1)) for m in range(Lf)]
    return v,c,out
for r in range(t):
    zero=all(all(x[u]==x[0] for u in range(t)) for x in A[r])
    if zero: print(f't={t} α={alpha} r={r}: componente nulla'); continue
    res=[]
    for b in range(1,t):
        T=ser_mul(A[r],invF(b))
        rm=rational_multiple(T)
        if rm in (None,'no'): continue
        m0,s=rm
        v,c,e=eta_exps(s)
        P=t*t
        per=all(e[n-1]==e[(n-1)%P] for n in range(P+1,len(e)+1)) if len(e)>P else None
        res.append((b, 'periodico' if per else ('?' if per is None else 'non periodico'), [str(x) for x in e[:P]] if per or per is None else ''))
    print(f't={t} α={alpha} r={r}:', res if res else 'nessun β')
