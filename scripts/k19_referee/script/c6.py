# exact rank and crank distributions mod 125 at n = 74, 99, 124 (independent of the repo)
NM=124; Z=125
def zero(): return [[0]*Z for _ in range(NM+1)]
def div(A,s,k):   # A /= (1 - z^s q^k)
    for n in range(k,NM+1):
        src=A[n-k]; dst=A[n]
        for r in range(Z): dst[(r+s)%Z]+=src[r]
def mulminus(A,k): # A *= (1 - q^k)
    for n in range(NM,k-1,-1):
        src=A[n-k]; dst=A[n]
        for r in range(Z): dst[r]-=src[r]
R=zero()
m=0
while m*m<=NM:
    T=zero(); T[m*m][0]=1
    for k in range(1,m+1): div(T,1,k); div(T,-1,k)
    for n in range(NM+1):
        for r in range(Z): R[n][r]+=T[n][r]
    m+=1
C=zero(); C[0][0]=1
for k in range(1,NM+1): mulminus(C,k); div(C,1,k); div(C,-1,k)
p=[sum(R[n]) for n in range(NM+1)]
assert p[124]==2841940500 and sum(C[124])==p[124], (p[124],sum(C[124]))
def eq(v,M): 
    h=[sum(v[r] for r in range(Z) if r%M==i) for i in range(M)]
    return len(set(h))==1
for name,A in (("rank",R),("crank",C)):
    for n in (24,49,74,99,124):
        print(name,n,"mod5",eq(A[n],5),"mod25",eq(A[n],25),"mod125",eq(A[n],125))
