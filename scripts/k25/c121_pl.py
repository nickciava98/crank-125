"""Row 6, modulus 121 (Proposition H_t: a crank mod 121 on P_{121k+116} follows from one on the 11-cores of
121j + 116).  Family PL_11: (crank_GKS(kappa), L_c . r(kappa) mod 11), with r the r-vector of the 11-core
(cells of content = k mod 11) and one linear form L_c in F_11^11 for each value c of the GKS crank (pieces), as the
second coordinate of GKS for 25 (crank of gamma, linear in r mod 5 on each crank piece).
Search: for each piece, all L in F_11^11 / (1,...,1) (L_10 = 0; adding (1,...,1) shifts by |kappa|), up to
scalar, with S(L) = sum_kappa zeta^{L.r} = 0; S(L) = 0 iff the 11 classes are equal (the counts are integers and
1 + zeta + ... + zeta^10 is the only relation), so one root suffices.  Half split: L = (L_a, L_b), coordinates 0-4
and 5-9; for each L_a (up to scalar) scatter zeta^{L_a.x_a} on x_b and take the 5-dim FFT over L_b.
A float zero is only a candidate: every candidate is rechecked with integer counts.
Usage: c121_pl.py t n1,n2,... [pieces...]  (piece -1 = all cores: search of the first coordinate)  (t = 5 is the control: GKS for 25 must be found)"""
import sys, time, itertools
from collections import Counter, defaultdict
import numpy as np
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto, from_abacus, rvec, gks_crank
t = int(sys.argv[1]); h = (t - 1) // 2; D = t - 1 - h
ns = [int(x) for x in sys.argv[2].split(',')]; pieces = [int(x) for x in sys.argv[3:]] or list(range(t))
def canon(L):
    a = next(x for x in L if x % t); inv = pow(a, -1, t)
    return tuple(x * inv % t for x in L)
t0 = time.time()
inter = {}
for n in ns:
    pts = defaultdict(list)
    for size, c in cores_upto(t, n):
        if size != n: continue
        kap = from_abacus(list(c), [()] * t, t)
        r = rvec(kap, t)
        pts[gks_crank(kap, t)].append(tuple(x % t for x in r))
        pts[-1].append(tuple(x % t for x in r))           # piece -1: all cores (first coordinate)
    print(f"n = {n}: {len(pts[-1])} cores, pieces {sorted((k, len(v)) for k, v in pts.items() if k >= 0)} "
          f"[{time.time() - t0:.0f}s]", flush=True)
    zeta = np.exp(2j * np.pi * np.arange(t) / t)
    La_list = [La for La in itertools.product(range(t), repeat=h)
               if all(x == 0 for x in La) or next(x for x in La if x) == 1]
    for c in pieces:
        P = np.array(pts[c], dtype=np.int64)
        xa, xb = P[:, :h], P[:, h:t - 1]
        idx_b = np.ravel_multi_index(xb.T, (t,) * D)
        tol = 1e-6 * len(P)
        cands = []
        for La in La_list:
            ph = zeta[(xa @ np.array(La)) % t]
            T = np.bincount(idx_b, weights=ph.real, minlength=t ** D) + 1j * np.bincount(idx_b, weights=ph.imag, minlength=t ** D)
            S = np.fft.fftn(T.reshape((t,) * D))      # at k: sum_x zeta^{La.xa - k.xb}, i.e. L_b = -k
            for Lb in zip(*np.nonzero(np.abs(S) < tol)):
                L = tuple(La) + tuple(int(-v) % t for v in Lb) + (0,)
                if any(L): cands.append(L)
        good = []
        for L in set(cands):
            cnt = Counter(sum(a * b for a, b in zip(L, x)) % t for x in pts[c])
            if len(cnt) == t and len(set(cnt.values())) == 1: good.append(canon(L))
        good = set(good); inter[c] = good if c not in inter else inter[c] & good
        print(f"piece {c}: {len(P)} cores, {len(set(cands))} float candidates, {len(good)} exact up to scalar, {len(inter[c])} on all n so far: "
              f"{sorted(inter[c])[:6]} [{time.time() - t0:.0f}s]", flush=True)

print("done", flush=True)
