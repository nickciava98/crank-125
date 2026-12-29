"""Riga 7, Lemma A nella forma «crank»: per α ≢ 0 e r = 0..3, in x = q^5,
   A_{α,r}(x) = c_{α,r} · E(x^5)^3 · G(x)^(1-r) · H(x)^(r-2) · F(ω^α, x),
F(ζ,x) = (x;x)_∞ / ((ζx;x)_∞ (ζ^{-1}x;x)_∞) la funzione generatrice del crank di Andrews–Garvan,
c_{α,0} = 1, c_{α,1} = ω^{-α}, c_{α,2} = 1 + ω^α, c_{α,3} = -(1 + ω^{-α}); A_{α,4} = 0.
Controllo esatto in ℤ[ω] (vettori di 5 interi modulo (1,…,1)) fino a x^L."""
import itertools, sys
L=int(sys.argv[1]) if len(sys.argv)>1 else 100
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
def eq(x,y): d=[x[i]-y[i] for i in range(5)]; return all(t==d[0] for t in d)
def mulw(x,y):
    z=[0]*5
    for i in range(5):
        if x[i]:
            for j in range(5): z[(i+j)%5]+=x[i]*y[j]
    return z
def sermul(f,g):
    h=[[0]*5 for _ in range(L+1)]
    for i in range(L+1):
        if any(f[i]):
            for j in range(L+1-i):
                if any(g[j]): h[i+j]=[h[i+j][k]+t for k,t in enumerate(mulw(f[i],g[j]))]
    return h
def one(): return [[1,0,0,0,0]]+[[0]*5 for _ in range(L)]
def mulfac(f,n,k,e):   # f · (1 - ω^k x^n)^e, e = ±1
    f=[v[:] for v in f]
    if e==1:
        for m in range(L,n-1,-1):
            src=f[m-n]; f[m]=[f[m][(t)]-src[(t-k)%5] for t in range(5)]
    else:
        for m in range(n,L+1):
            src=f[m-n]; f[m]=[f[m][t]+src[(t-k)%5] for t in range(5)]
    return f
ok=True
for a in range(1,5):
    F=one()
    for n in range(1,L+1):
        F=mulfac(F,n,0,1); F=mulfac(F,n,a%5,-1); F=mulfac(F,n,(-a)%5,-1)
    for r in range(5):
        if r==4:
            z=all(eq(A[a][4][m],[0]*5) for m in range(L+1)); ok&=z; print(f'α={a} r=4: nulla {z}'); continue
        P=[v[:] for v in F]
        for n in range(1,L+1):
            e5=3 if n%5==0 else 0
            for _ in range(e5): P=mulfac(P,n,0,1)
            g=(1-r) if n%5 in (1,4) else 0    # G^(1-r): G = ∏_{±1}(1-x^n)^{-1}
            h=(r-2) if n%5 in (2,3) else 0
            for _ in range(abs(g)): P=mulfac(P,n,0,-1 if g>0 else 1)
            for _ in range(abs(h)): P=mulfac(P,n,0,-1 if h>0 else 1)
        cw={0:[1,0,0,0,0],1:None,2:None,3:None}
        c=[0]*5
        if r==0: c[0]=1
        if r==1: c[(-a)%5]=1
        if r==2: c[0]+=1; c[a%5]+=1
        if r==3: c[0]-=1; c[(-a)%5]-=1
        bad=sum(1 for m in range(L+1) if not eq(A[a][r][m],mulw(c,P[m])))
        ok&=bad==0
        print(f'α={a} r={r}: discordanze fino a x^{L} = {bad}')
print('TUTTO OK' if ok else 'DISCORDANZE')
