"""Riga 7: 5-dissezione di A_α (verifica numerica esatta in ℤ[ω] fino a x^L).
Congettura: A_α(q) = Σ_{r=0}^{3} q^r A_r(q^5), con, in x = q^5,
  A_r(x) = E(x^5)^3 E(x^25) / (G(x)^r H(x)^(3-r)) · ( a_r / H(x^5) + x · b_r / G(x^5) ),   A_4 = 0,
a_r, b_r ∈ ℤ[ω] costanti che dipendono da α. Stampa a_r, b_r e le discordanze."""
import itertools, sys
L=int(sys.argv[1]) if len(sys.argv)>1 else 80
M5=5*L+4
R=1
while 2.5*(R-1)**2 <= M5+50: R+=1
N=[[[0]*(L+1) for v in range(5)] for r in range(5)]
for c in itertools.product(range(-R,R+1),repeat=4):
    cc=list(c)+[-sum(c)]
    sz=(5*sum(x*x for x in cc))//2+sum(i*cc[i] for i in range(5))
    if 0<=sz<=M5: N[sz%5][sum(i*i*cc[i] for i in range(5))%5][sz//5]+=1
def prod(exps):
    f=[0]*(L+1); f[0]=1
    for n in range(1,L+1):
        e=exps(n)
        for _ in range(abs(e)):
            if e>0:
                for m in range(L,n-1,-1): f[m]-=f[m-n]
            else:
                for m in range(n,L+1): f[m]+=f[m-n]
    return f
def ex(r, last):   # E(x^5)^3 E(x^25) / (G^r H^(3-r)) / (H(x^5) se last=='H' else G(x^5))
    def e(n):
        v=0
        if n%5 in (1,4): v+=r
        if n%5 in (2,3): v+=3-r
        if n%5==0: v+=3
        if n%25==0: v+=1
        if last=='H' and n%25 in (10,15): v+=1
        if last=='G' and n%25 in (5,20): v+=1
        return v
    return prod(e)
# ℤ[ω] come vettori di 5 interi modulo (1,1,1,1,1): normalizzo togliendo il coeff. di ω^4
def norm(v): return tuple(v[i]-v[4] for i in range(4))
ok=True
for alpha in range(1,5):
    out=[]
    for r in range(5):
        A=[norm([N[r][v][m] if False else sum(N[r][u][m] for u in range(5) if (alpha*u)%5==k) for k in range(5)]) for m in range(L+1)]
        if r==4:
            out.append('A4=0' if all(a==(0,0,0,0) for a in A) else 'A4≠0'); continue
        X=ex(r,'H'); Y=[0]+ex(r,'G')[:L]
        # a = A[0]/X[0] (X[0]=1), poi b dal primo coefficiente utile
        a=A[0]
        b=tuple(A[1][i]-a[i]*X[1] for i in range(4))   # Y[1]=1
        bad=sum(1 for m in range(L+1) if tuple(a[i]*X[m]+b[i]*Y[m] for i in range(4))!=A[m])
        ok&= bad==0
        out.append(f'r{r}: a={list(a)} b={list(b)} disc={bad}')
    print(f'α={alpha}:', '; '.join(out))
print('TUTTO OK' if ok else 'DISCORDANZE')
