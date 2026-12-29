# Giro 7: celle minmax con |S| > m: struttura P . f_L . M . f_R . Q e insiemi S (come matrice 5x5 di 0/1) e rank.
import sys
from collections import Counter
from itertools import product
sys.path.insert(0, '.')
from l50_blocchi import free_blocks, refill, ordered, lam_of, pstats, W4
from clib import parts, iota


def cut_at(w, pos):
    """spezza w alla cella pos (deve essere un taglio)"""
    p = 0
    for i, ch in enumerate(w):
        if p == pos:
            return w[:i], w[i:]
        p += int(ch)
    assert p == pos
    return w, ''


n = int(sys.argv[1])
seen = set()
out = Counter()
for lam in parts(n):
    w = iota(lam)
    F = free_blocks(w, n)
    G = tuple(sorted({F[0], F[-1]}))
    key = (refill(w, n, {j: 0 for j in G}), G)
    if key in seen:
        continue
    seen.add(key)
    fills = list(product(range(5), repeat=len(G)))
    ws = [refill(w, n, dict(zip(G, f))) for f in fills]
    S = [(f, x) for f, x in zip(fills, ws) if ordered(x)]
    m = len(ws) // 5
    if len(S) <= m:
        continue
    b = key[0]
    L, R = G[0], G[-1]
    P, rest = cut_at(b, 5 * L)
    if len(G) == 2:
        mid, Q = cut_at(rest[4:], 5 * R - 5 * L - 4)
        Mw, Qw = mid, Q[4:]
    else:
        Mw, Qw = '', rest[4:]
    rk = Counter(pstats(lam_of(x))[1] % 5 for f, x in S)
    mat = ''.join(str(f) for f, x in S)
    print(len(G), 'P=', P, 'M=', Mw, 'Q=', Qw, '|S|', len(S), 'S', [''.join(map(str, f)) for f, x in S],
          'rank max mult', max(rk.values()))
