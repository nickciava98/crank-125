"""Riga 7: verifica della riduzione  (dissezione di A_α) + (Kronecker per B_j)  ⇒  forma chiusa di V/E.
(1) B_j(q) = E(q^25)^2 [ψ1 q G²/H + (ψ1+ψ2) q² G + (ψ1−ψ2) q³ H + ψ2 q⁴ H²/G], G = G(q^5), H = H(q^5): controllo esatto
    fino a q^L sulla definizione B_j = Σ_{5∤t} Σ_{k|t} ψ_j(k) q^t.
(2) W0 = ψ2 a0 + (ψ1−ψ2) a1 + (ψ1+ψ2) a2 + ψ1 a3, W1 = idem con b_r (a_r, b_r di adiss.py): confronto con k78."""
import sys
L=int(sys.argv[1]) if len(sys.argv)>1 else 400
def red(a): return (a[0]-a[4],a[1]-a[4],a[2]-a[4],a[3]-a[4])
def w(e): v=[0]*5; v[e%5]=1; return red(v)
def add(x,y): return tuple(x[i]+y[i] for i in range(4))
def sub(x,y): return tuple(x[i]-y[i] for i in range(4))
def mul(x,y):
    z=[0]*8
    for i in range(4):
        for k in range(4): z[i+k]+=x[i]*y[k]
    v=[z[0]+z[5],z[1]+z[6],z[2]+z[7],z[3],z[4]]
    return red(v)
def sc(c,x): return tuple(c*t for t in x)
Z=(0,0,0,0)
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
def ser(shift, exps): f=prod(exps); return [0]*shift+f[:L+1-shift]
def E25(n): return 1 if n%25==0 else 0
def G(n): return -1 if n%25 in (5,20) else 0
def H(n): return -1 if n%25 in (10,15) else 0
t1=ser(1,lambda n:2*E25(n)+2*G(n)-H(n))
t2=ser(2,lambda n:2*E25(n)+G(n))
t3=ser(3,lambda n:2*E25(n)+H(n))
t4=ser(4,lambda n:2*E25(n)+2*H(n)-G(n))
ok=True
for j in range(1,5):
    psi={1:w(0),4:sc(-1,w(0)),2:add(add(w(0),w(2*j)),w(3*j)),3:add(w(j),w(4*j))}
    B=[Z]*(L+1)
    for t in range(1,L+1):
        if t%5:
            s=Z
            for k in range(1,t+1):
                if t%k==0: s=add(s,psi[k%5])
            B[t]=s
    p1,p2=psi[1],psi[2]
    rhs=[add(add(sc(t1[m],p1),sc(t2[m],add(p1,p2))),add(sc(t3[m],sub(p1,p2)),sc(t4[m],p2))) for m in range(L+1)]
    bad=sum(1 for m in range(L+1) if rhs[m]!=B[m]); ok&=bad==0
    print(f'(1) j={j}: discordanze B_j fino a q^{L} = {bad}')
ab={1:([(1,0,0,0),(-1,-1,-1,-1),(1,1,0,0),(0,1,1,1)],[(-1,0,-1,-1),(1,0,0,1),(0,0,0,-1),(0,0,1,0)]),
    2:([(1,0,0,0),(0,0,0,1),(1,0,1,0),(-1,0,0,-1)],[(0,0,1,1),(1,1,0,0),(0,-1,0,0),(-1,-1,-1,-1)]),
    3:([(1,0,0,0),(0,0,1,0),(1,0,0,1),(-1,0,-1,0)],[(0,0,1,1),(0,-1,-1,-1),(1,1,1,1),(0,1,0,0)]),
    4:([(1,0,0,0),(0,1,0,0),(0,-1,-1,-1),(-1,-1,0,0)],[(-1,0,-1,-1),(1,0,1,0),(0,0,-1,0),(0,0,0,1)])}
k78={(1,1):((2,1,1,3),(-4,-2,-1,-4)),(1,2):((1,3,0,-2),(4,2,2,1)),(2,1):((1,-2,3,0),(2,-1,0,-2)),(2,2):((1,2,0,-1),(-3,-3,-1,1)),
     (3,1):((3,2,2,5),(3,1,-1,1)),(3,2):((-1,-2,-3,-2),(0,3,4,2)),(4,1):((1,-1,2,0),(-2,2,-2,1)),(4,2):((-2,-3,-5,-3),(2,-2,-1,0))}
for a in range(1,5):
    for j in range(1,5):
        p1=w(0); p2=add(add(w(0),w(2*j)),w(3*j))
        cf=[p2,sub(p1,p2),add(p1,p2),p1]
        A,Bb=ab[a]
        W0=Z; W1=Z
        for r in range(4): W0=add(W0,mul(cf[r],A[r])); W1=add(W1,mul(cf[r],Bb[r]))
        jj=j if j in (1,2) else 5-j
        good=(W0,W1)==k78[(a,jj)]; ok&=good
        print(f'(2) α={a} j={j}: W0={list(W0)} W1={list(W1)} {"= k78" if good else "DIVERSO da k78"}')
print('TUTTO OK' if ok else 'DISCORDANZE')
