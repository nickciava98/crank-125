"""Row 10, rm family: cells (s, r(core), m_0..m_4) mod 5, m_i = |Q_i|.  Exact law: cores of size n - 5s times the
law of (m mod 5) over 5-tuples of partitions of total s (DP over the five components).  Cell certificate as in
cell_cert_core.py.  Usage: cell_cert_rm.py B n [n ...]"""
import sys, itertools
from collections import defaultdict
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto, from_abacus, rvec, pvec
B = int(sys.argv[1])
for n in map(int, sys.argv[2:]):
    p = pvec(n)
    cores = []
    for size, c in cores_upto(5, n):
        if (n - size) % 5 == 0:
            kap = from_abacus(list(c), [()] * 5, 5)
            cores.append(((n - size) // 5, tuple(x % 5 for x in rvec(kap, 5))))
    S = max(s for s, _ in cores)
    L = [defaultdict(int) for _ in range(S + 1)]; L[0][()] = 1
    for i in range(5):
        new = [defaultdict(int) for _ in range(S + 1)]
        for a in range(S + 1):
            for key, x in L[a].items():
                for m in range(S - a + 1):
                    new[a + m][key + (m % 5,)] += x * p[m]
        L = new
    cells = defaultdict(int)
    for s, r in cores:
        for key, x in L[s].items():
            cells[(s % 5, r, key)] += x
    items = sorted(cells.items(), key=lambda kv: -kv[1]); w = [v for _, v in items]
    N = sum(w); assert N == p[n]; tt = N // B
    res = None
    if w[0] > tt:
        res = f'cell {items[0][0]} has {w[0]} = {w[0] / tt:.4f} t partitions, more than a class'
    else:
        for ci, v in enumerate(w):
            rr = tt - v
            others = [u for j, u in enumerate(w) if j != ci and u <= rr]
            if not others:
                if rr:
                    res = f'cell {items[ci][0]}: nothing fits'
                    break
                continue
            kmax = rr // min(others)
            if kmax > 4:
                continue
            Sx = set(others); P = {x + y for x, y in itertools.combinations_with_replacement(others, 2)}
            hit = (rr in Sx) or (kmax >= 2 and rr in P) or (kmax >= 3 and any(rr - x in P for x in others)) \
                or (kmax >= 4 and any(rr - y in P for y in P))
            if not hit:
                res = f'cell {items[ci][0]} = {v / tt:.4f} t: complement not a sum of <= {kmax} other cells'
                break
    print(f'n = {n}, rm, B = {B}, cells {len(w)}, largest {w[0] / tt:.4f} t: ' +
          (('IMPOSSIBLE, ' + res) if res else 'no certificate'), flush=True)
