import sys
from collections import Counter
sys.path.insert(0, '.')
from l50_blocchi import free_blocks, refill, ordered, lam_of, pstats, comps
for n in map(int, sys.argv[1:]):
    k = (n - 4) // 5
    seen = set()
    for w in comps(n):
        F = free_blocks(w, n)
        if len(F) != 1:
            continue
        key = refill(w, n, {F[0]: 0})
        if key in seen:
            continue
        ws = [refill(w, n, {F[0]: i}) for i in range(5)]
        S = [(i, x) for i, x in enumerate(ws) if ordered(x)]
        seen.add(key)
        if S:
            print(n, 'L', F[0], 'base', key, 'S', [i for i, x in S], 'rank+k', [(pstats(lam_of(x))[1] + k) % 5 for i, x in S],
                  'kappa', [pstats(lam_of(x))[2] for i, x in S])
