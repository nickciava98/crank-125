# Brute-force check of v6.c on small N: exact D_e mod z^25-1 by direct product, evaluated mod P.
import random, subprocess, sys
P=536870501; W5=162756549; W25=140890501
NMAX=14
def exact(e,nmax):
    f=[[0]*25 for _ in range(nmax+1)]; f[0][0]=1
    for idx,ej in enumerate(e):
        j=idx-3
        for k in range(1,nmax+1):
            for _ in range(abs(ej)):
                if ej>0:   # divide by (1 - z^j q^k)
                    for n in range(k,nmax+1):
                        for r in range(25): f[n][r]+=f[n-k][(r-j)%25]
                else:      # multiply by (1 - z^j q^k)
                    for n in range(nmax,k-1,-1):
                        for r in range(25): f[n][r]-=f[n-k][(r-j)%25]
    return f
def partitions(n,maxp=None):
    if maxp is None: maxp=n
    if n==0: yield []; return
    for k in range(min(n,maxp),0,-1):
        for p in partitions(n-k,k): yield [k]+p
def crank(l):
    w=l.count(1)
    if w==0: return l[0]
    mu=sum(1 for x in l if x>w)
    return mu-w
# 1) Dyson crank: F_e vs partitions
f=exact([0,0,1,-1,1,0,0],NMAX); ok=True
for n in range(2,NMAX+1):
    d=[0]*25
    for l in partitions(n): d[crank(l)%25]+=1
    ok&= (d==f[n])
print("crank vs F_e(Dyson) n=2..%d:"%NMAX, ok)
# 2) random e: C evaluation vs exact poly
random.seed(1); bad=0; tested=0
for t in range(25):
    while True:
        e=[random.randint(-5,5) for _ in range(6)]; e6=1-sum(e)
        if -5<=e6<=5: e.append(e6); break
    f=exact(e,NMAX)
    out=subprocess.run(["./v6",str(P),"single"]+[str(x) for x in e]+[str(NMAX)],capture_output=True,text=True).stdout.split("\n")
    vals={}
    for line in out:
        if line.strip():
            ri,n,v=map(int,line.split()); vals[(ri,n)]=v
    for n in range(NMAX+1):
        for ri,w in ((0,W5),(1,W25)):
            ev=sum(c*pow(w,r,P) for r,c in enumerate(f[n]))%P
            tested+=1; bad+= (ev!=vals[(ri,n)])
print("random e: evaluations compared=%d mismatches=%d"%(tested,bad))
