import sys
sys.path.insert(0,'.')
from decomp_check import partitions, five_decomp
# for all partitions of n, if it's a 5-core (all |Q_r|=0), record c and size; check size formula
def core_size_formula(c, t=5):
    return (t*sum(x*x for x in c) + 2*sum(i*x for i,x in enumerate(c)))//2
for n in range(0, 30):
    for lam in partitions(n):
        L=len(lam); N=5*((L+10)//5+2)
        c, sizeQ, quo = five_decomp(lam, N)
        if all(s==0 for s in sizeQ):   # 5-core
            f = core_size_formula(c,5)
            if f != n:
                print(f"MISMATCH n={n} lam={lam} c={c} formula={f}")
print("charge-size formula check done (no MISMATCH printed = OK)")
# count 5-cores of n via charge vectors with the formula, compare to GF
from collections import defaultdict
def count_cores_formula(maxn, t=5, R=20):
    import itertools
    cnt=defaultdict(int)
    # iterate c_1..c_4, c_0=-(sum)
    for c1 in range(-R,R+1):
     for c2 in range(-R,R+1):
      for c3 in range(-R,R+1):
       for c4 in range(-R,R+1):
        c0=-(c1+c2+c3+c4); c=(c0,c1,c2,c3,c4)
        s=core_size_formula(c,5)
        if 0<=s<=maxn: cnt[s]+=1
    return cnt
cnt=count_cores_formula(29)
print("5-cores by formula:", [cnt[i] for i in range(10)])
