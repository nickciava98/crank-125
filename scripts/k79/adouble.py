"""Riga 7: test di A_α(q) = c · E(q^5) E(q^25) · F(ω^α, q^5) · F(ω^β, q) per qualche β, c (F crank di Andrews–Garvan).
Esatto in ℤ[ω] fino a q^N; c dal primo coefficiente (proporzionalità per prodotti incrociati)."""
import itertools, sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 150
R=1
while 2.5*(R-1)**2 <= N+50: R+=1
A={a:[[0]*5 for _ in range(N+1)] for a in range(1,5)}
for c in itertools.product(range(-R,R+1),repeat=4):
    cc=list(c)+[-sum(c)]
    sz=(5*sum(x*x for x in cc))//2+sum(i*cc[i] for i in range(5))
    if 0<=sz<=N:
        Q=sum(i*i*cc[i] for i in range(5))
        for a in range(1,5): A[a][sz][(a*Q)%5]+=1
def mulw(x,y):
    z=[0]*5
    for i in range(5):
        if x[i]:
            for j in range(5): z[(i+j)%5]+=x[i]*y[j]
    return z
def eq(x,y): d=[x[i]-y[i] for i in range(5)]; return all(t==d[0] for t in d)
def mulfac(f,n,k,e):
    f=[v[:] for v in f]
    if e==1:
        for m in range(N,n-1,-1):
            src=f[m-n]; f[m]=[f[m][t]-src[(t-k)%5] for t in range(5)]
    else:
        for m in range(n,N+1):
            src=f[m-n]; f[m]=[f[m][t]+src[(t-k)%5] for t in range(5)]
    return f
def crank(s,b):   # F(ω^b, q^s)
    f=[[1,0,0,0,0]]+[[0]*5 for _ in range(N)]
    for n in range(s,N+1,s):
        f=mulfac(f,n,0,1); f=mulfac(f,n,b%5,-1); f=mulfac(f,n,(-b)%5,-1)
    return f
def Epow(f,s):
    for n in range(s,N+1,s): f=mulfac(f,n,0,1)
    return f
for a in range(1,5):
    base=Epow(Epow(crank(5,a),5),25)
    for b in range(5):
        P=[[0]*5 for _ in range(N+1)]
        C=crank(1,b)
        for i in range(N+1):
            if any(base[i]):
                for j in range(N+1-i): P[i+j]=[P[i+j][t]+u for t,u in enumerate(mulw(base[i],C[j]))]
        m0=0
        ok=all(eq(mulw(A[a][m],P[m0]),mulw(P[m],A[a][m0])) for m in range(N+1))
        if ok: print(f'α={a}: β={b} proporzionale, c = A[0]/P[0] = {A[a][0]}/{P[0]}')
print('fine')
