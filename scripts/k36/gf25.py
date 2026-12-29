# number of 25-cores of n via gen func prod (1-q^{25k})^25 / prod(1-q^k)
N=124; t=25
num=[0]*(N+1); num[0]=1
# prod (1-q^{tk})^t  -- multiply (1-q^{tk}) t times for each k
for k in range(1, N//t+1):
    for _ in range(t):
        for i in range(N, t*k-1, -1):
            num[i]-=num[i-t*k]
# divide by prod(1-q^k): multiply by 1/(1-q^k) = sum, i.e. partition-convolution
den=num[:]
for k in range(1,N+1):
    for i in range(k,N+1):
        den[i]+=den[i-k]
for m in [24,49,74,99,124]:
    print(f"25-cores of {m}: {den[m]}")
