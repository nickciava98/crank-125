# Numerical check of the statement of Triple.jtp_coeff (independent of the Lean proof).
import sys
def tri(m): return m*(m-1)//2
def lhs(a,b,c,n,M):
    p=[0]*(M+1); p[0]=1
    for k in range(n):
        for e in (a+c*k, b+c*k, c*(k+1)):
            if e<=M:
                for i in range(M,e-1,-1): p[i]-=p[i-e]
    return p
def rhs(a,b,c,n,N):
    s=sum((-1)**j for j in range(n+1) if a*j+c*tri(j)==N)
    s+=sum((-1)**(i+1) for i in range(n) if b*(i+1)+c*tri(i+1)==N)
    return s
bad=0; tot=0
for (a,b) in [(1,4),(2,3),(10,15),(5,20),(1,1),(3,7)]:
    c=a+b; M=80
    for N in range(M+1):
        n=2*N
        tot+=1
        if lhs(a,b,c,n,N)[N]!=rhs(a,b,c,n,N): bad+=1
# negative control: wrong sign convention must fail somewhere
neg=sum(1 for N in range(1,40) if lhs(1,4,5,2*N,N)[N]!=sum(1 for j in range(2*N+1) if j+5*tri(j)==N)+sum(1 for i in range(2*N) if 4*(i+1)+5*tri(i+1)==N))
print(f"jtp_coeff statement: {tot} cases, {bad} mismatches; negative control (no signs): {neg} mismatches (must be > 0)")

# jtpz_coeff: z a unit of Z/p (z = 3, p = 101), w = z^{-1}
p=101; z=3; w=pow(z,-1,p)
def lhsz(c,n,M):
    P=[0]*(M+1); P[0]=1
    def mulf(coef,e):  # multiply by (1 - coef*X^e)
        for i in range(M,-1,-1):
            if i-e>=0: P[i]=(P[i]-coef*P[i-e])%p
    for k in range(n):
        mulf(z,c*k) if c*k>0 else None
        if c*k==0:
            for i in range(M+1): P[i]=P[i]*(1-z)%p
        mulf(w,c*(k+1)); mulf(1,c*(k+1))
    return P
def rhsz(c,n,N):
    s=sum(((-1)**j)*pow(z,j,p) for j in range(n+1) if c*tri(j)==N)
    s+=sum(((-1)**(i+1))*pow(w,i+1,p) for i in range(n) if c*tri(i+2)==N)
    return s%p
badz=0; totz=0
for c in (1,2,5):
    for N in range(0,61):
        n=2*N+2; totz+=1
        if lhsz(c,n,N)[N]!=rhsz(c,n,N): badz+=1
# negative control: right-hand side with w^(i+1) replaced by z^(i+1) must fail somewhere
def rhsz_bad(c,n,N):
    s=sum(((-1)**j)*pow(z,j,p) for j in range(n+1) if c*tri(j)==N)
    s+=sum(((-1)**(i+1))*pow(z,i+1,p) for i in range(n) if c*tri(i+2)==N)
    return s%p
negz=sum(1 for c in (1,2,5) for N in range(0,61) if lhsz(c,2*N+2,N)[N]!=rhsz_bad(c,2*N+2,N))
print(f"jtpz_coeff statement (Z/101, z=3): {totz} cases, {badz} mismatches; negative control (w -> z): {negz} mismatches (must be > 0)")

# dissect_theta: sum_j (-1)^j zeta^{2j} x^{j(j-1)/2} = (1-z^2) f(-x^10,-x^15) + (z^4-z^3) x f(-x^5,-x^20),
# checked in Z[zeta] = Z[t]/(1+t+t^2+t^3+t^4) (vectors of 4 integers, basis 1,t,t^2,t^3)
def red(v):  # v: list of 5 coefficients of 1..t^4 -> reduce t^4 = -(1+t+t^2+t^3)
    return [v[i]-v[4] for i in range(4)]
def zp(k):
    v=[0]*5; v[k%5]=1; return red(v)
def add(a,b): return [x+y for x,y in zip(a,b)]
def sc(c,a): return [c*x for x in a]
M=200
lhs=[[0]*4 for _ in range(M+1)]
for j in range(-40,41):
    e=j*(j-1)//2
    if 0<=e<=M: lhs[e]=add(lhs[e], sc((-1)**abs(j), zp(2*j)))
f10=[0]*(M+1); f5=[0]*(M+1)
for m in range(-10,11):
    e=(25*m*m-5*m)//2
    if 0<=e<=M: f10[e]+=(-1)**abs(m)
    e=1+(25*m*m-15*m)//2
    if 0<=e<=M: f5[e]+=(-1)**abs(m)
c1=add(zp(0),sc(-1,zp(2))); c2=add(zp(4),sc(-1,zp(3)))
bad=sum(1 for N in range(M+1) if lhs[N]!=add(sc(f10[N],c1),sc(f5[N],c2)))
badneg=sum(1 for N in range(M+1) if lhs[N]!=add(sc(f10[N],c1),sc(f5[N],add(zp(4),zp(3)))))
print(f"dissect_theta statement (Z[zeta], N <= {M}): {bad} mismatches; negative control (zeta^4+zeta^3): {badneg} mismatches (must be > 0)")

# dissect_Q3: [x^N] (x;x)(zeta^2 x;x)(zeta^3 x;x) = [x^N] f(-x^10,-x^15) + (zeta + zeta^4) [x^(N-1)] f(-x^5,-x^20),
# zeta = exp(2 pi i/5) in floating point, truncated products as in Lean (Q3, P25), n = 2N + 2
import cmath
zc=cmath.exp(2j*cmath.pi/5)
def trunc(factors,M):
    P=[0j]*(M+1); P[0]=1
    for coef,e in factors:
        for i in range(M,-1,-1):
            if i-e>=0: P[i]-=coef*P[i-e]
    return P
badq=0; negq=0; MQ=60
for N in range(1,MQ+1):
    n=2*N+2
    Q=trunc([(c,k+1) for k in range(n) for c in (zc**2,zc**3,1)],N)
    P10=trunc([(1,e) for k in range(n) for e in (10+25*k,15+25*k,25*(k+1))],N)
    P5=trunc([(1,e) for k in range(n) for e in (5+25*k,20+25*k,25*(k+1))],N)
    if abs(Q[N]-(P10[N]+(zc+zc**4)*P5[N-1]))>1e-6: badq+=1
    if abs(Q[N]-(P10[N]+(zc**2+zc**3)*P5[N-1]))>1e-6: negq+=1
print(f"dissect_Q3 statement (zeta = e^(2 pi i/5), 1 <= N <= {MQ}): {badq} mismatches; negative control (zeta^2 + zeta^3): {negq} mismatches (must be > 0)")

# inv_D2s_eq: 1/((zeta x;x)(zeta^4 x;x)) = G(x^5) + (zeta + zeta^4) x H(x^5), G(q) = 1/prod_{n = +-1 (5)}(1-q^n), H similarly,
# zeta = e^(2 pi i/5), up to x^MG
MG=150
def inv_series(P,M):
    I=[0j]*(M+1); I[0]=1/P[0]
    for n in range(1,M+1): I[n]=-sum(P[k]*I[n-k] for k in range(1,n+1))/P[0]
    return I
D=trunc([(c,k) for k in range(1,MG+1) for c in (zc,zc**4)],MG)
lhsg=inv_series(D,MG)
Gi=trunc([(1,5*m) for m in range(1,MG+1) if m%5 in (1,4)],MG); G=inv_series(Gi,MG)
Hi=trunc([(1,5*m) for m in range(1,MG+1) if m%5 in (2,3)],MG); H=inv_series(Hi,MG)
def check(cf):
    return sum(1 for N in range(MG+1) if abs(lhsg[N]-(G[N]+(cf*H[N-1] if N>=1 else 0)))>1e-6)
print(f"inv_D2s_eq statement (zeta = e^(2 pi i/5), N <= {MG}): {check(zc+zc**4)} mismatches; negative control (coefficient zeta^2+zeta^3): {check(zc**2+zc**3)} mismatches (must be > 0)")
