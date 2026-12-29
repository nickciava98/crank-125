# independent check of row 5: Pi(3,5) at n=74,99,124, levels 5 and 25, own prime, divisor-sum log series
import numpy as np, itertools, time
def isprime(n):
    if n<2: return False
    for p in range(2,int(n**.5)+1):
        if n%p==0: return False
    return True
P=10**9+1
while not (P%125==1 and isprime(P)): P+=1
# element of order 125
h=2
while True:
    g=pow(h,(P-1)//125,P)
    if pow(g,25,P)!=1: break
    h+=1
print("P",P,"g",g)
NMAX=124; NS=(74,99,124)
js=list(range(-3,4))
E=np.array([e for e in itertools.product(range(-5,6),repeat=7) if sum(e)==1],dtype=np.int64)
print(len(E))
inv=[0]+[pow(m,P-2,P) for m in range(1,NMAX+1)]
def run(order):
    z=pow(g,125//order,P)
    # sigma_j(N) = sum_{m|N} z^{j m}/m
    sig=np.zeros((7,NMAX+1),dtype=np.int64)
    for a,j in enumerate(js):
        for N in range(1,NMAX+1):
            s=0
            for m in range(1,N+1):
                if N%m==0: s=(s+pow(z,(j*m)%order,P)*inv[m])%P
            sig[a,N]=s
    res={n:[] for n in NS}
    CH=60000
    for c0 in range(0,len(E),CH):
        e=E[c0:c0+CH]%P
        L=np.zeros((len(e),NMAX+1),dtype=np.int64)
        for a in range(7):
            L=(L+(e[:,a:a+1]*sig[a][None,:])%P)%P
        kL=(L*np.arange(NMAX+1)[None,:])%P
        F=np.zeros_like(L); F[:,0]=1
        for N in range(1,NMAX+1):
            s=np.zeros(len(e),dtype=np.int64)
            for k in range(1,N+1):
                s=(s+(kL[:,k]*F[:,N-k])%P)%P
            F[:,N]=(s*inv[N])%P
        for n in NS: res[n].extend((c0+np.nonzero(F[:,n]==0)[0]).tolist())
    return res
t=time.time()
r5=run(5); print("level5 zeros",{n:len(v) for n,v in r5.items()},time.time()-t)
r25=run(25); print("level25 zeros",{n:len(v) for n,v in r25.items()},time.time()-t)
crank=[i for i,e in enumerate(E) if tuple(e)==(0,0,1,-1,1,0,0)]
print("crank idx",crank,"in level5 zeros at 124:",crank[0] in set(r5[124]))
