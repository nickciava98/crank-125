# Check: for every N = 4 mod 5, N <= 124, the 5-cores of size N have content sum equidistributed mod 5
# (so kappa + f(quotient) is equidistributed mod 5 on P_n, n = 4 mod 5, for every f).
import itertools, collections
B = 100
res = collections.defaultdict(lambda: [0]*5)
R = 9
for c in itertools.product(range(-R, R+1), repeat=4):
    c = list(c) + [-sum(c)]
    if abs(c[4]) > R: continue
    beads = sorted([r + 5*j for r in range(5) for j in range(B//5 + c[r])], reverse=True)
    lam = [b - (len(beads) - 1 - i) for i, b in enumerate(beads)]
    lam = [x for x in lam if x > 0]
    N = sum(lam)
    if N > 124: continue
    cs = sum(j - i for i, x in enumerate(lam) for j in range(x))
    res[N][cs % 5] += 1
bad = [N for N in res if N % 5 == 4 and len(set(res[N])) > 1]
print("sizes N = 4 mod 5 with 5-cores:", sorted(N for N in res if N % 5 == 4))
print("not equidistributed:", bad)
print({N: res[N] for N in sorted(res) if N % 5 == 4 and N <= 49})
