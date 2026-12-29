import numpy as np, sys, itertools
n=int(sys.argv[1])
PR=[1073741789,1073741783,1073741741]
AX=(1,2,3,4)
def shift(h,d):
    return np.roll(h,shift=d,axis=AX) if any(d) else h
def run(delta,start,word):
    q=start; d=[0,0,0,0]
    for x in word:
        d[2*q+x-1]=(d[2*q+x-1]+1)%5; q=delta[q][x-1]
    return tuple(d),q
def fin(q,dtype):
    h=np.zeros((2,5,5,5,5),dtype=dtype)
    h[(q,0,0,0,0)]=1; return h
def hist_W(delta):
    H=[[None,None] for _ in range(n+1)]
    for r in range(n+1):
        for q in range(2):
            if r==0: H[r][q]=fin(q,object); continue
            h=np.zeros((2,5,5,5,5),dtype=object)
            for x in (1,2):
                if r-x>=0:
                    d,q2=run(delta,q,[x]); h=h+shift(H[r-x][q2],d)
            H[r][q]=h
    return H[n][0]
def hist_ordered(delta):
    # K[rem][q] for block sequences with all t >= t_cur
    K=[[fin(q,np.int64) if rem==0 else np.zeros((2,5,5,5,5),np.int64) for q in range(2)] for rem in range(n+1)]
    for t in range(n,-1,-1):
        blk=[run(delta,q,[2]+[1]*t) for q in range(2)]
        for rem in range(2+t,n+1):
            for q in range(2):
                d,q2=blk[q]
                K[rem][q]=K[rem][q]+shift(K[rem-2-t][q2],d)
    tot=np.zeros((2,5,5,5,5),np.int64)
    for a in range(n+1):
        d,q=run(delta,0,[1]*a)
        tot=tot+shift(K[n-a][q],d)
    return tot
# value matrix for (a,f)
grid=np.array(list(itertools.product(range(2),range(5),range(5),range(5),range(5))))  # rows in C-order of hist
coef=np.array(list(itertools.product(range(5),repeat=6)))  # a0..a3,f0,f1
V=(coef[:,:4]@grid[:,1:].T + np.where(grid[:,0]==0, coef[:,4:5], coef[:,5:6]))%5
OH=[(V==r).astype(np.int64) for r in range(5)]
F=[0,1,1]
for i in range(3,n+3): F.append(F[-1]+F[-2])
total=None; results={}
for flat in itertools.product(range(2),repeat=4):
    delta=[[flat[0],flat[1]],[flat[2],flat[3]]]
    W=hist_W(delta); O=hist_ordered(delta)
    E=W-O.astype(object)
    if total is None:
        total=(int(W.sum()),int(O.sum()),int(E.sum()))
        assert total[0]==F[n+1]
    eqmask=np.ones(len(coef),bool)
    Ef=E.ravel()
    for P in PR:
        Em=np.array([int(v)%P for v in Ef],np.int64)
        S=[(oh@Em)%P for oh in OH]
        for r in range(1,5): eqmask&=(S[r]==S[0])
    results[str(delta)]=int(eqmask.sum())
print(f"n={n} |W|={total[0]} ordered={total[1]} |E|={total[2]}")
for k,v in results.items(): print(" delta",k,"equidistributed (a,f) mod 5:",v)
print("total over all delta:",sum(results.values()))
