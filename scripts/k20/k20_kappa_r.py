# Check of the level-5 formula of the corrected depth-2 space (ramo-F §2d, RF-002):
#   |kappa_r| = sum_u u*d_{5u+r} - c_r(c_r - 1)/2  (mod 5),
# d = charges of the 25-abacus of lambda (beads a multiple of 25), c_i = sum_v d_{5v+i}, kappa_r = 5-core of the
# component Q_r of the 5-quotient (read on the 5-abacus with the same beads).  Brute force on all partitions n <= N.
import sys
def partitions(n, m=None):
    if m is None: m = n
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for p in partitions(n - k, k): yield (k,) + p
def beta(lam, B): return [ (lam[i] if i < len(lam) else 0) - (i + 1) + B for i in range(B) ]
def from_beta(bs):
    bs = sorted(bs, reverse=True); B = len(bs)
    lam = [bs[i] - (B - 1 - i) for i in range(B)]
    return tuple(x for x in lam if x > 0)
def core(lam, t):
    B = t * ((len(lam) + t - 1) // t + 1)
    bs = set(beta(lam, B)); ch = True
    while ch:
        ch = False
        for x in sorted(bs):
            if x - t >= 0 and x - t not in bs: bs.remove(x); bs.add(x - t); ch = True; break
    return from_beta(bs)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20
bad = tot = 0
for n in range(N + 1):
    for lam in partitions(n):
        B = 25 * ((len(lam) + 24) // 25 + 1)
        bs = beta(lam, B)
        d = [sum(1 for x in bs if x % 25 == j) - B // 25 for j in range(25)]
        c = [sum(d[5*v + i] for v in range(5)) for i in range(5)]
        for r in range(5):
            Q = from_beta([(x - r) // 5 for x in bs if x % 5 == r])
            k = core(Q, 5)
            lhs = sum(k) % 5
            rhs = (sum(u * d[5*u + r] for u in range(5)) - 3 * c[r] * (c[r] - 1)) % 5   # 3 = 1/2 mod 5
            tot += 1; bad += (lhs != rhs)
print(f"n <= {N}: {tot} pairs (lambda, r), mismatches {bad}")
