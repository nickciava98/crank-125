"""Riga 7, metodo di Berkovich–Garvan: T_{r,m}(q) = Σ_{n∈ℤ⁵, Σn=m, Σ i nᵢ ≡ r (5)} ω^{αQ(n)} q^{e(n)}, e(n) = Σ(5nᵢ²/2 + i nᵢ)
(esponenti in ½ℤ: si usa 2e). Per ogni (r, m) controlla se T_{r,m} = costante · serie razionale e se la serie è un prodotto
con esponenti periodici (in q^{1/2}... si lavora con la variabile y = q^{1/2} e si dissezionano gli esponenti)."""
import itertools, sys
from fractions import Fraction
N=int(sys.argv[1]) if len(sys.argv)>1 else 400   # ordine in y = q^{1/2}
alpha=int(sys.argv[2]) if len(sys.argv)>2 else 1
R=1
while 5*(R-1)**2/2 <= N/2+60: R+=1
T={}
for n in itertools.product(range(-R,R+1),repeat=5):
    m=sum(n)
    if not 0<=m<=4: continue
    e2=sum(5*x*x+2*i*x for i,x in enumerate(n))     # 2e
    r=sum(i*x for i,x in enumerate(n))%5
    if e2>N: continue
    key=(r,m)
    if key not in T: T[key]={}
    d=T[key]; v=(alpha*sum(i*i*x for i,x in enumerate(n)))%5
    if e2 not in d: d[e2]=[0]*5
    d[e2][v]+=1
def rational(d):
    ks=sorted(k for k,v in d.items() if any(t!=v[0] for t in v))
    if not ks: return None
    b=d[ks[0]]; k=next(u for u in range(1,5) if b[u]!=b[0]); out={}
    for e in ks:
        x=d[e]; s=Fraction(x[k]-x[0],b[k]-b[0])
        if any(Fraction(x[u]-x[0])!=s*(b[u]-b[0]) for u in range(5)): return 'no'
        out[e]=s
    return ks[0],b,out
for (r,m) in sorted(T):
    res=rational(T[(r,m)])
    if res is None: print(f'r={r} m={m}: nulla'); continue
    if res=='no': print(f'r={r} m={m}: non proporzionale a una serie razionale'); continue
    e0,b,out=res
    steps=sorted(set(e-e0 for e in out))
    g=0
    from math import gcd
    for s in steps: g=gcd(g,s)
    print(f'r={r} m={m}: proporzionale a serie razionale, primo esponente 2e={e0}, passo {g}, coeff. guida {b}')

# --- seconda parte: T_{r,m} / F(ω^β, q^5) per β = ±α, ±2α: proporzionale a una serie razionale? (variabile y = q^{1/2})
def mulfac(f,n,k,e,L):
    f=[v[:] for v in f]
    if e==1:
        for t in range(L,n-1,-1):
            src=f[t-n]; f[t]=[f[t][u]-src[(u-k)%5] for u in range(5)]
    else:
        for t in range(n,L+1):
            src=f[t-n]; f[t]=[f[t][u]+src[(u-k)%5] for u in range(5)]
    return f
def mulw(x,y):
    z=[0]*5
    for i in range(5):
        if x[i]:
            for j in range(5): z[(i+j)%5]+=x[i]*y[j]
    return z
print('--- diviso per F(ω^β, q^5)')
for (r,m) in sorted(T):
    d=T[(r,m)]
    if all(all(t==v[0] for t in v) for v in d.values()): continue
    e0=min(e for e,v in d.items() if any(t!=v[0] for t in v))
    L=N-e0
    ser=[[0]*5 for _ in range(L+1)]
    for e,v in d.items():
        if e>=e0 and e-e0<=L: ser[e-e0]=v[:]
    found=[]
    for beta in (alpha,2*alpha):
        inv=[[1,0,0,0,0]]+[[0]*5 for _ in range(L)]
        for n in range(10,L+1,10):   # 1/F(ζ,q^5) = (ζq^5)(ζ^-1 q^5)/(q^5) ; q^5 = y^10
            inv=mulfac(inv,n,beta%5,1,L); inv=mulfac(inv,n,(-beta)%5,1,L); inv=mulfac(inv,n,0,-1,L)
        P=[[0]*5 for _ in range(L+1)]
        for i in range(L+1):
            if any(ser[i]):
                for j in range(L+1-i):
                    if any(inv[j]): P[i+j]=[P[i+j][u]+t for u,t in enumerate(mulw(ser[i],inv[j]))]
        dd={i:P[i] for i in range(L+1)}
        res=rational(dd)
        if res not in (None,'no'): found.append(beta%5)
    print(f'r={r} m={m}: diviso per F(ω^β,q^5) razionale per β in {found}')
