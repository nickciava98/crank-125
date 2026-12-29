"""Row 10, rm family with one m-direction: cells (s, r(core), b.m) mod 5 for a fixed b in F_5^5 (m_i = |Q_i|).  A
program whose LIN forms use the quotient sizes only through b.m is a function of these cells.  For every b up to a
nonzero scalar (781 classes, b = 0 included) apply the cell certificate (cell_cert_core.py) to the exact law.
Usage: cell_cert_b.py B n"""
import sys, itertools
from collections import defaultdict
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto, from_abacus, rvec, pvec
B = int(sys.argv[1]); n = int(sys.argv[2]); t5 = 5
p = pvec(n)
cores = []
for size, c in cores_upto(5, n):
    if (n - size) % 5 == 0:
        kap = from_abacus(list(c), [()] * 5, 5)
        cores.append(((n - size) // 5, tuple(x % 5 for x in rvec(kap, 5))))


def law_b(b, S):
    L = [[0] * 5 for _ in range(S + 1)]; L[0][0] = 1
    for i in range(5):
        new = [[0] * 5 for _ in range(S + 1)]
        for a in range(S + 1):
            for v in range(5):
                x = L[a][v]
                if x:
                    for m in range(S - a + 1):
                        new[a + m][(v + b[i] * m) % 5] += x * p[m]
        L = new
    return L


S = max(s for s, _ in cores)
reps = [b for b in itertools.product(range(5), repeat=5)
        if not any(b) or b[next(i for i in range(5) if b[i])] == 1]
res_all = {'impossible': 0, 'none': 0}; worst = None
for b in reps:
    Lb = law_b(b, S)
    cells = defaultdict(int)
    for s, r in cores:
        for v in range(5):
            if Lb[s][v]:
                cells[(s % 5, r, v)] += Lb[s][v]
    w = sorted(cells.values(), reverse=True); N = sum(w); assert N == p[n]
    tt = N // B; ok_cert = w[0] > tt
    if not ok_cert:
        for ci, v in enumerate(w):
            rr = tt - v
            others = [u for j, u in enumerate(w) if j != ci and u <= rr]
            if not others:
                ok_cert = rr > 0; break
            kmax = rr // min(others)
            if kmax > 4:
                continue
            Sx = set(others); P = {x + y for x, y in itertools.combinations_with_replacement(others, 2)}
            hit = (rr in Sx) or (kmax >= 2 and rr in P) or (kmax >= 3 and any(rr - x in P for x in others)) \
                or (kmax >= 4 and any(rr - y in P for y in P))
            if not hit:
                ok_cert = True; break
    res_all['impossible' if ok_cert else 'none'] += 1
    if not ok_cert:
        print('no certificate for b =', b, 'largest cell', round(w[0] / tt, 4), flush=True)
    if worst is None or w[0] / tt < worst[0]:
        worst = (w[0] / tt, b)
print(f'n = {n}, B = {B}: {len(reps)} directions b, certificate for {res_all["impossible"]}, '
      f'none for {res_all["none"]}; smallest largest-cell ratio {worst[0]:.4f} at b = {worst[1]}')
