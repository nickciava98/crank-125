import sys, random
sys.path.insert(0, sys.path[0])
from ref import S
from functools import lru_cache
sys.setrecursionlimit(10000)
@lru_cache(None)
def P(n, m):
    if n == 0: return 1
    return sum(P(n - k, k) for k in range(1, min(n, m) + 1))
def rand_part(n):
    lam = []; m = n
    while n:
        r = random.randrange(P(n, m))
        for k in range(min(n, m), 0, -1):
            c = P(n - k, k)
            if r < c: break
            r -= c
        lam.append(k); n -= k; m = k
    return tuple(lam)
def rank_mod5(rows):
    rows = [list(r) for r in rows]; rk = 0; ncol = len(rows[0]); piv=[]
    for c in range(ncol):
        p = next((i for i in range(rk, len(rows)) if rows[i][c] % 5), None)
        if p is None: continue
        rows[rk], rows[p] = rows[p], rows[rk]
        inv = pow(rows[rk][c], -1, 5)
        rows[rk] = [x * inv % 5 for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % 5:
                f = rows[i][c]; rows[i] = [(x - f * y) % 5 for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk, rows[:rk]
if __name__ == "__main__":
  n = int(sys.argv[1]); N = int(sys.argv[2])
  random.seed(1)
  vs = [S(rand_part(n)) for _ in range(N)]
  v0 = vs[0]
  rk, basis = rank_mod5([[(a - b) % 5 for a, b in zip(v, v0)] for v in vs[1:]])
  print("rank", rk)
  for b in basis: print(b)
