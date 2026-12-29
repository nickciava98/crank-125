"""Riga 7: (i) 1/((ζx;x)(ζ⁻¹x;x)) = G(x⁵) + (ζ+ζ⁻¹) x H(x⁵) per ζ = ω^α, α = 1..4, esatta fino a x^L;
(ii) K = ψ₂c₀ + (ψ₁−ψ₂)c₁ + (ψ₁+ψ₂)c₂ + ψ₁c₃ e confronto W0 = K, W1 = K(ω^α+ω^{-α}) con la tabella di k78."""
import sys
L=int(sys.argv[1]) if len(sys.argv)>1 else 400
def red(v): return tuple(v[i]-v[4] for i in range(4))
def mulw(x,y):
    z=[0]*5
    for i in range(5):
        if x[i]:
            for j in range(5): z[(i+j)%5]+=x[i]*y[j]
    return z
def mulfac(f,n,k,e):
    f=[v[:] for v in f]
    if e==1:
        for m in range(L,n-1,-1):
            src=f[m-n]; f[m]=[f[m][u]-src[(u-k)%5] for u in range(5)]
    else:
        for m in range(n,L+1):
            src=f[m-n]; f[m]=[f[m][u]+src[(u-k)%5] for u in range(5)]
    return f
ok=True
for a in range(1,5):
    f=[[1,0,0,0,0]]+[[0]*5 for _ in range(L)]
    for n in range(1,L+1): f=mulfac(f,n,a,-1); f=mulfac(f,n,-a,-1)
    G=[[1,0,0,0,0]]+[[0]*5 for _ in range(L)]; H=[v[:] for v in G]
    for n in range(5,L+1,5):
        if (n//5)%5 in (1,4): G=mulfac(G,n,0,-1)
        if (n//5)%5 in (2,3): H=mulfac(H,n,0,-1)
    s=[0]*5; s[a%5]+=1; s[(-a)%5]+=1
    rhs=[G[m][:] for m in range(L+1)]
    for m in range(1,L+1): rhs[m]=[rhs[m][u]+t for u,t in enumerate(mulw(s,H[m-1]))]
    bad=sum(1 for m in range(L+1) if red(rhs[m])!=red(f[m])); ok&=bad==0
    print(f'(i) α={a}: discordanze fino a x^{L} = {bad}')
k78={(1,1):((2,1,1,3),(-4,-2,-1,-4)),(1,2):((1,3,0,-2),(4,2,2,1)),(2,1):((1,-2,3,0),(2,-1,0,-2)),(2,2):((1,2,0,-1),(-3,-3,-1,1)),
     (3,1):((3,2,2,5),(3,1,-1,1)),(3,2):((-1,-2,-3,-2),(0,3,4,2)),(4,1):((1,-1,2,0),(-2,2,-2,1)),(4,2):((-2,-3,-5,-3),(2,-2,-1,0))}
def w(e): v=[0]*5; v[e%5]=1; return v
def add(*xs): return [sum(x[i] for x in xs) for i in range(5)]
def neg(x): return [-t for t in x]
for a in range(1,5):
    for j in range(1,5):
        p1=w(0); p2=add(w(0),w(2*j),w(3*j))
        c=[w(0), w(-a), add(w(0),w(a)), neg(add(w(0),w(-a)))]
        K=add(mulw(p2,c[0]), mulw(add(p1,neg(p2)),c[1]), mulw(add(p1,p2),c[2]), mulw(p1,c[3]))
        W1=mulw(K,add(w(a),w(-a)))
        jj=j if j in (1,2) else 5-j
        g=(red(K),red(W1))==k78[(a,jj)]; ok&=g
        print(f'(ii) α={a} j={j}: K={list(red(K))} K(ω^α+ω^-α)={list(red(W1))} {"= k78" if g else "DIVERSO"}')
print('TUTTO OK' if ok else 'DISCORDANZE')
