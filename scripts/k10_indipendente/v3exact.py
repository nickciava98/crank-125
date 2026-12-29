import sys, random
def series(e, N, M):
    # exact coefficients of [q^n] F_e in Z[z]/(z^M-1), n<=N
    g=[None]*(N+1)
    for m in range(1,N+1):
        v=[0]*M
        for j in range(7): v[((j-3)*m)%M]+=e[j]
        g[m]=v
    b=[None]*(N+1)
    for k in range(1,N+1):
        v=[0]*M
        for m in range(1,k+1):
            if k%m==0:
                for r in range(M): v[r]+=(k//m)*g[m][r]
        b[k]=v
    f=[[1]+[0]*(M-1)]
    for n in range(1,N+1):
        acc=[0]*M
        for k in range(1,n+1):
            bk=b[k]; fk=f[n-k]
            for i in range(M):
                if bk[i]:
                    x=bk[i]
                    for j in range(M):
                        if fk[j]: acc[(i+j)%M]+=x*fk[j]
        assert all(a%n==0 for a in acc)
        f.append([a//n for a in acc])
    return f
rows=[l.split() for l in open(sys.argv[1])]
cand=[tuple(map(int,r[:7])) for r in rows if r[9][2:]=="00"]
ok=0
for e in cand:
    f=series(e,124,5)
    if len(set(f[124]))==1 and sum(f[124])==2841940500: ok+=1
print("N=124 mod5 candidates",len(cand),"exactly equidistributed",ok)
# non-candidates: exact check that they are NOT (sample)
random.seed(1)
non=[tuple(map(int,r[:7])) for r in rows if r[9][2:]!="00"]
bad=sum(1 for e in random.sample(non,300) if len(set(series(e,124,5)[124]))==1)
print("sample 300 non-candidates exactly equidistributed mod5:",bad)
# mod 25 exact spot check, N=74 and 124
P=1000000801
def zeta():
    for g in range(2,P):
        z=pow(g,(P-1)//25,P)
        if pow(z,5,P)!=1: return z
z=zeta()
mism=0; const=0
for e in random.sample([tuple(map(int,r[:7])) for r in rows],int(sys.argv[2])):
    f=series(e,124,25)
    for N in (74,124):
        c=f[N]; const+= len(set(c))==1
        val=sum(c[r]*pow(z,r,P) for r in range(25))%P
        row=[r for r in rows if tuple(map(int,r[:7]))==e][0]
        flag=row[7 if N==74 else 9][0]
        mism+= (val!=0)!=(flag=="1")
print("mod25 exact spot-check: constant",const,"mismatch vs C",mism)
