"""Row 10, cell certificate.  A statistic that factors through a cell map P_n -> C (here the shape cells: flag
[omega = 0], lam_1, ell, omega, g, all mod 5) is equidistributed in B classes only if the cells can be grouped into B
groups of total p(n)/B each.  Certificate of impossibility: a cell c such that t - |c| (t = p(n)/B) is not the sum of
the sizes of a set of other cells.  Since every other cell has size >= m, such a set has at most floor((t-|c|)/m)
cells; when that bound is <= 4 the test is exhaustive with a table of pair sums (pairs of distinct cells; the test
also allows a cell to be repeated, so a negative answer is a fortiori a certificate).
Usage: cell_cert.py B n [n ...]   (law_<n>.npy from forms_law.py)"""
import sys, itertools
import numpy as np
B = int(sys.argv[1]); LAW = 'law_{n}.npy' if B % 5 == 0 and B != 121 else 'law_t%d_{n}.npy' % {121: 11, 343: 7, 49: 7, 1331: 11, 11: 11, 7: 7}[B]
for n in map(int, sys.argv[2:]):
    L = np.load(LAW.format(n=n), allow_pickle=True)
    cells = sorted(((idx, int(L[idx])) for idx in np.ndindex(L.shape) if L[idx]), key=lambda c: -c[1])
    w = [v for _, v in cells]; N = sum(w)
    if N % B:
        print(f'n = {n}: p(n) not divisible by {B}'); continue
    t = N // B; found = None
    for ci, (idx, v) in enumerate(cells):
        r = t - v
        if r < 0:
            found = (idx, v, 'larger than a class'); break
        others = [u for j, u in enumerate(w) if j != ci and u <= r]
        if r == 0:
            continue
        if not others:
            found = (idx, v, 'no other cell fits'); break
        kmax = r // min(others)
        if kmax > 4:
            continue                                   # test not exhaustive for this cell: skip it
        S = set(others)
        P = {a + b for a, b in itertools.combinations_with_replacement(others, 2)}
        ok = (r in S) or (kmax >= 2 and r in P) or (kmax >= 3 and any(r - a in P for a in others)) \
            or (kmax >= 4 and any(r - s in P for s in P))
        if not ok:
            found = (idx, v, f'complement {r} = {r / t:.4f} t is not a sum of at most {kmax} other cells '
                             f'(smallest other cell {min(others)} = {min(others) / t:.4f} t)')
            break
    if found:
        idx, v, why = found
        print(f'n = {n}, B = {B}: IMPOSSIBLE. cell (flag, lam1, ell, omega, g) = {tuple(map(int, idx))}, '
              f'size {v} = {v / t:.4f} t, t = p(n)/{B} = {t}: {why}')
    else:
        print(f'n = {n}, B = {B}: no certificate from a single cell')
