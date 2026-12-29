import sys
from collections import Counter, defaultdict
sys.path.insert(0, '.')
from l50_blocchi import comps, free_blocks, refill, ordered, lam_of, label, pstats
n = int(sys.argv[1]); show1 = len(sys.argv) > 2
cells = defaultdict(list)
for w in comps(n):
    F = free_blocks(w, n); G = tuple(sorted({F[0], F[-1]}))
    cells[(refill(w, n, {j: 0 for j in G}), G)].append(w)
for (key, G), ws in cells.items():
    S = [w for w in ws if ordered(w)]
    m = len(ws) // 5
    ks = Counter(pstats(lam_of(w))[2] % 5 for w in S)
    if (S and max(ks.values()) > m) or (show1 and len(G) == 1 and S):
        print('G', G, 'base', key, '|S|', len(S), 'kappa', dict(ks))
        for w in S:
            print('   ', w, [label(w, j) for j in G], lam_of(w), pstats(lam_of(w)))
