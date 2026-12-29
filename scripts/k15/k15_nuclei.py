# Row 2, depth 2, level 5: C_alpha(y) = sum over 5-cores kappa of y^|kappa| zeta^(alpha.c(kappa)), alpha in F_5^5/diag.
# Checks |kappa| = sum_i i c_i (mod 5) (so a twist zeta^(beta |kappa|) is alpha -> alpha + beta*(0,1,2,3,4)), and counts
# the distinct series mod y^25 (exact, as count vectors over the residues of alpha.c mod 5).
import itertools, collections
NMAX = 124
cores = []                                    # (c, |kappa|)
R = 9
for c4 in itertools.product(range(-R, R+1), repeat=4):
    c = list(c4) + [-sum(c4)]
    if abs(c[4]) > R: continue
    size = (5*sum(x*x for x in c))//2 + sum(i*x for i, x in enumerate(c))
    if size <= NMAX: cores.append((tuple(c), size))
assert all(((5*sum(x*x for x in c)) % 2 == 0) for c, _ in cores)
print("5-cores with |kappa| <=", NMAX, ":", len(cores))
print("|kappa| = sum i c_i mod 5 for all:", all(sz % 5 == sum(i*x for i, x in enumerate(c)) % 5 for c, sz in cores))
# check against the classical count: number of 5-cores of each size = coefficient of prod (1-q^5k)^5/(1-q^k)
N = 60; P = [1] + [0]*N
for k in range(1, N+1):
    for m in range(k, N+1): P[m] += P[m-k]
G = P[:]
for k in range(1, N//5 + 1):
    for _ in range(5):
        for m in range(N, 5*k - 1, -1): G[m] -= G[m - 5*k]
cnt = collections.Counter(sz for _, sz in cores)
print("core counts agree with the product formula up to", N, ":", all(cnt.get(m, 0) == G[m] for m in range(N+1)))
def series(alpha, D=24):
    out = []
    for d in range(D+1):
        h = [0]*5
        for c, sz in cores:
            if sz == d: h[sum(a*x for a, x in zip(alpha, c)) % 5] += 1
        out.append(tuple(x - min(h) for x in h))   # element of Z[zeta]: counts up to adding the all-ones vector
    return tuple(out)
S = {}
for a in itertools.product(range(5), repeat=4):
    S[(0,) + a] = series((0,) + a)
print("distinct C_alpha mod y^25 over 625 alpha:", len(set(S.values())))
