"""Row 6, modulus t^2 on t-cores: Z/t^2-linear statistics L.r mod t^2 (r the r-vector of the core).
Equidistribution mod t^2 forces L mod t to be equidistributed mod t, hence (unique line, c121_pl.py) L = u*G mod t,
G the GKS crank; scaling by u^-1 we take L = G~ + t*L', G~ a fixed integer lift, L' in F_t^t / (1,...,1).
For k prime to t, S(kL) is a Galois conjugate of S(L) = sum omega^{L.r} (omega of order t^2, integer counts), and
for k = t k' the condition is the level-t one, true for G; so L is equidistributed mod t^2 iff S(L) = 0.
S(L) = sum_r omega^{G~.r} zeta^{L'.r}: weighted scatter on half of the coordinates and FFT on the other half.
Float zeros are candidates, rechecked with exact counts.  Usage: c121_lift.py t n1,n2,... [base line, default GKS]"""
import sys, time, itertools
from collections import Counter
import numpy as np
sys.path.insert(0, '../../toolkit')
from ctk import cores_upto, from_abacus, rvec, GKS_R
t = int(sys.argv[1]); ns = [int(x) for x in sys.argv[2].split(',')]
h = (t - 1) // 2; D = t - 1 - h; M = t * t
G = [x % M for x in (eval(sys.argv[3]) if len(sys.argv) > 3 else GKS_R[t])]   # optional base line (control)
inter = None; t0 = time.time()
for n in ns:
    R = np.array([rvec(from_abacus(list(c), [()] * t, t), t) for s, c in cores_upto(t, n) if s == n], dtype=np.int64)
    w0 = np.exp(2j * np.pi * ((R @ np.array(G)) % M) / M)
    x = R % t; xa, xb = x[:, :h], x[:, h:t - 1]
    idx_b = np.ravel_multi_index(xb.T, (t,) * D)
    zeta = np.exp(2j * np.pi * np.arange(t) / t)
    cands = []
    for La in itertools.product(range(t), repeat=h):
        ph = w0 * zeta[(xa @ np.array(La)) % t]
        T = np.bincount(idx_b, weights=ph.real, minlength=t ** D) + 1j * np.bincount(idx_b, weights=ph.imag, minlength=t ** D)
        S = np.fft.fftn(T.reshape((t,) * D))
        for Lb in zip(*np.nonzero(np.abs(S) < 1e-6 * len(R))):
            cands.append(tuple(La) + tuple(int(-v) % t for v in Lb) + (0,))
    good = set()
    for Lp in set(cands):
        L = [(g + t * l) % M for g, l in zip(G, Lp)]
        cnt = Counter(int(v) for v in (R @ np.array(L)) % M)
        if len(cnt) == M and len(set(cnt.values())) == 1: good.add(Lp)
    inter = good if inter is None else inter & good
    print(f"t = {t}, n = {n}: {len(R)} cores, {len(set(cands))} float candidates, {len(good)} exact L', "
          f"{len(inter)} valid for all n so far {sorted(inter)[:4]} [{time.time() - t0:.0f}s]", flush=True)
print("done", flush=True)
