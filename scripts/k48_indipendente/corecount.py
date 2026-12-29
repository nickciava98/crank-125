N=200
a=[0]*(N+1); a[0]=1
for k in range(1,N+1):
    for i in range(k,N+1): a[i]+=a[i-k]
for k in range(1,N//5+1):
    for _ in range(5):
        for i in range(N,5*k-1,-1): a[i]-=a[i-5*k]
print("5-nuclei di taglia<=200 da serie generatrice:", sum(a), " di taglia=4 mod 5:", sum(a[i] for i in range(N+1) if i%5==4))
