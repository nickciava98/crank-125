import sys
from collections import defaultdict
def counts(maxm, t=25, R=9):
    UP = 2*maxm + 2*sum(range(t))   # generous transient upper bound
    states = {(0,0):1}
    for i in range(t):
        ns = defaultdict(int)
        for (s,S2),cnt in states.items():
            for c in range(-R, R+1):
                nS2 = S2 + t*c*c + 2*i*c
                if nS2 > UP or nS2 < -UP: continue
                ns[(s+c, nS2)] += cnt
        states = ns
    return {m: states.get((0,2*m),0) for m in range(maxm+1)}
c=counts(124,25,int(sys.argv[1]) if len(sys.argv)>1 else 9)
for m in [24,49,74,99,124]:
    print(f"25-cores of {m}: {c[m]}")
