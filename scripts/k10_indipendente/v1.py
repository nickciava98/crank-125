import numpy as np
N=60000; M=125
p=[0]*(N+1); p[0]=1
pent=[]
k=1
while True:
    g1=k*(3*k-1)//2; g2=k*(3*k+1)//2
    if g1>N: break
    s=1 if k%2 else -1
    pent.append((g1,s));
    if g2<=N: pent.append((g2,s))
    k+=1
for n in range(1,N+1):
    t=0
    for g,s in pent:
        if g>n: break
        t+=s*p[n-g]
    p[n]=t%M
# exact check of small values
assert p[100]%M==190569292%M and p[124]%M==2841940500%M
F=[0]*(N+3); F[1]=F[2]=1
for i in range(3,N+3): F[i]=(F[i-1]+F[i-2])%M
c=[(F[n+1]-p[n])%M for n in range(N+1)]
def good(arr):
    return [r for r in range(M) if all(arr[n]==0 for n in range(r,N+1,M))]
print("p:",good(p))
print("c:",good(c))
