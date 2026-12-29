"""Riga 7: forma a prodotto del Lemma A. Per α ≢ 0 e r = 0..3 cerca k ∈ ℤ/5 e c ∈ ℚ(ω) con
   A_{α,r}(x) = c · f(-x,-x^4)^r · f(-x^2,-x^3)^(3-r) · f(-ω^k, -ω^(-k) x),
f(a,b) = Σ a^{n(n+1)/2} b^{n(n-1)/2} (Ramanujan), quindi f(-ω^k,-ω^{-k}x) = Σ_n (-1)^n ω^{kn} x^{n(n-1)/2}.
Aritmetica esatta in ℤ[ω] (vettori di 5 interi modulo (1,1,1,1,1)); c si legge dal primo coefficiente non nullo."""
import itertools, sys
from fractions import Fraction
L=int(sys.argv[1]) if len(sys.argv)>1 else 60
M5=5*L+4
R=1
while 2.5*(R-1)**2 <= M5+50: R+=1
A={a:[[[0]*5 for _ in range(L+1)] for r in range(5)] for a in range(1,5)}
for c in itertools.product(range(-R,R+1),repeat=4):
    cc=list(c)+[-sum(c)]
    sz=(5*sum(x*x for x in cc))//2+sum(i*cc[i] for i in range(5))
    if 0<=sz<=M5:
        Q=sum(i*i*cc[i] for i in range(5))
        for a in range(1,5): A[a][sz%5][sz//5][(a*Q)%5]+=1
def nz(v): return any(v[i]!=v[0] for i in range(5))
def mul(x,y):
    z=[0]*5
    for i in range(5):
        if x[i]:
            for j in range(5): z[(i+j)%5]+=x[i]*y[j]
    return z
def smul(c,x): return [c*t for t in x]
def add(x,y): return [x[i]+y[i] for i in range(5)]
def eq(x,y): d=[x[i]-y[i] for i in range(5)]; return all(t==d[0] for t in d)
def theta(a):   # f(-x^a,-x^{5-a}) = Σ (-1)^n x^{(5n^2+(5-2a)n)/2}
    f=[0]*(L+1)
    for n in range(-L,L+1):
        e=(5*n*n+(5-2*a)*n)//2
        if 0<=e<=L: f[e]+=(-1)**(n%2)
    return f
def thz(k):
    f=[[0]*5 for _ in range(L+1)]
    for n in range(-L-2,L+3):
        e=n*(n-1)//2
        if 0<=e<=L: f[e][(k*n)%5]+=(-1)**(n%2)
    return f
def smulser(f,g):  # integer series times ℤ[ω] series
    h=[[0]*5 for _ in range(L+1)]
    for i,x in enumerate(f):
        if x:
            for j in range(L+1-i):
                h[i+j]=add(h[i+j],smul(x,g[j]))
    return h
def iprod(f,g):
    h=[0]*(L+1)
    for i,x in enumerate(f):
        if x:
            for j in range(L+1-i): h[i+j]+=x*g[j]
    return h
t1,t2=theta(1),theta(2)
ok=True
for a in range(1,5):
    for r in range(4):
        base=[1]+[0]*L
        for _ in range(r): base=iprod(base,t1)
        for _ in range(3-r): base=iprod(base,t2)
        found=[]
        for k in range(1,5):
            P=smulser(base,thz(k))
            # cerca c ∈ ℤ[ω] con A = c·P: P[0]=1-ω^? ... risolvo c·P[m0] = A[m0] provando c fra combinazioni piccole
            m0=next(m for m in range(L+1) if nz(P[m]))
            if all(eq(mul(A[a][r][m],P[m0]),mul(P[m],A[a][r][m0])) for m in range(L+1)):
                found.append((k,'c = A[m0]/P[m0]', m0, A[a][r][m0], P[m0]))
        ok&=len(found)>0
        print(f'α={a} r={r}: (k, c in base 1..ω^4) = {found}')
print('TUTTO OK' if ok else 'MANCANO')
