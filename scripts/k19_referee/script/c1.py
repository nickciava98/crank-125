import math, sys
def pmod(N, M):
    p=[0]*(N+1); p[0]=1
    for n in range(1,N+1):
        s=0; k=1
        while True:
            g1=k*(3*k-1)//2
            if g1>n: break
            sg = 1 if k%2 else -1
            s+=sg*p[n-g1]
            g2=k*(3*k+1)//2
            if g2<=n: s+=sg*p[n-g2]
            k+=1
        p[n]=s%M
    return p
def fib(N,M):
    F=[0,1]
    for i in range(2,N+2): F.append((F[-1]+F[-2])%M)
    return F
N=12000
M=125*625  # compute mod 78125 to get mod 125 and 625
p=pmod(N, 5**7*7**3*11**2 if False else 5**6)
p125=[x%125 for x in p]
# check pentagonal vs 1/E small: exact p(100)
pe=pmod(200,10**40); assert pe[100]==190569292 and pe[200]==3972999029388
bad=[r for r in range(125) if all(p125[125*k+r]==0 for k in range((N-r)//125+1))]
print("B125a residues with 125|p for all k<=",N,":",bad)
F=fib(N+2,5**6)
c=[(F[n+1]-p[n])%125 for n in range(N+1)]
badc=[r for r in range(125) if all(c[125*k+r]==0 for k in range((N-r)//125+1))]
print("B125b residues with 125|c:",badc, " c(74)=",c[74]," c(99)=",c[99])
# also: does any r!=124 need Prop P? residues where 125|c fails only beyond k=0
print("p(124) mod 625 =",p[124]%625, " p(599) mod 625=",p[599]%625)
