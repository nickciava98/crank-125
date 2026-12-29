# Reference: X from the definitions, partition by partition (slow, small n)
import numpy as np, sys
def parts(n, mx=None):
    if mx is None: mx=n
    if n==0: yield []; return
    for k in range(min(n,mx),0,-1):
        for r in parts(n-k,k): yield [k]+r
def X(l):
    w=l.count(1)
    crank = l[0] if w==0 else sum(1 for x in l if x>w)-w
    dur=max([d for d in range(1,len(l)+1) if l[d-1]>=d]+[0])
    bg=sum((1 if i%2==1 else -1) for i,x in enumerate(l,1) if x%2==1)
    return [crank,len(l),l[0],dur,w,len(set(l)),bg,sum(x%2 for x in l),sum((i-1)*x for i,x in enumerate(l,1)),sum(x*x for x in l)]
n=int(sys.argv[1])
h=np.zeros(5**10,np.int64)
for l in parts(n):
    h[sum((v%5)*5**i for i,v in enumerate(X(l)))]+=1
c=np.fromfile(sys.argv[2],np.uint32).astype(np.int64)
print(n, h.sum(), (h==c).all())
