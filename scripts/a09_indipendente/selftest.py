import sys
from common import *
from collections import Counter

def core_from_c(c):
    M = 5 * (max(abs(x) for x in c) + 2)
    beads = []
    for r in range(5):
        cnt = M // 5 + c[r]
        beads += [5 * q + r for q in range(cnt)]
    beads.sort(reverse=True)
    Mt = len(beads)
    lam = [beads[i] - (Mt - 1 - i) for i in range(Mt)]
    return [x for x in lam if x > 0]

def is_5core(lam):
    c, Q = core_quotient(lam)
    return sum(sum(q) for q in Q) == 0

bad = 0
cnt = 0
for n in range(0, 31):
    for lam in partitions(n):
        c, Q = core_quotient(lam)
        core = core_from_c(c)
        if not is_5core(core) or n != sum(core) + 5 * sum(sum(q) for q in Q):
            bad += 1
        # M independence
        ell = len(lam)
        cnt += 1
print("core/quotient checks n<=30:", cnt, "bad", bad)
# M independence of c and Q
def cq_M(lam, M):
    ell=len(lam); beads=[[] for _ in range(5)]
    for i in range(1,M+1):
        b=(lam[i-1] if i<=ell else 0)+M-i; beads[b%5].append(b//5)
    c=[len(beads[r])-M//5 for r in range(5)]
    Q=[]
    for r in range(5):
        bs=beads[r];k=len(bs);Q.append([x for x in [bs[j]-(k-1-j) for j in range(k)] if x>0])
    return c,Q
badM=0
for lam in partitions(20):
    base=core_quotient(lam)
    for M in (25,30,35):
        if cq_M(lam,M)!=base: badM+=1
print("M-independence bad:", badM)
# phi/psi bijection
for n in (10, 15, 24):
    ok = all(psi(phi(l)) == l and is_ordered(phi(l)) for l in partitions(n))
    print("phi/psi n=%d ok=%s" % (n, ok))
# beta preserves core size, rotates kappa
badb=0
for lam in partitions(24):
    c,Q=core_quotient(lam)
    s=sum(core_from_c(c)); k=kappa(tuple(c)); b=beta_map(tuple(c))
    if sum(core_from_c(list(b)))!=s or kappa(b)!=(k+1)%5: badb+=1
print("beta checks bad:", badb)
