"""k64: piani ⟨L0, L'⟩ contenuti negli zeri Z(N) (cioè (L0, L') equidistribuita in (Z/5)^2 su R1'(K)), per L0 una delle
80 forme di C125 (k62/common_14_19_24.txt), e controllo esatto della legge congiunta in interi."""
import sys, ast, itertools, numpy as np
from collections import defaultdict
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
from ctk import cores_upto
import r1_plane as R

def digits(x):            # indice globale -> 13 cifre (a1..a4, n, k, m1, m2, m3, e1..e4) come in k62
    ai, bi, ei = x // 5 ** 9, (x // 625) % 3125, x % 625
    d = []
    for v, L in ((ai, 4), (bi, 5), (ei, 4)):
        d += [int(c) for c in np.base_repr(v, 5).zfill(L)]
    return np.array(d)
def index(d):
    d = [int(v) % 5 for v in d]
    f = lambda ds: int(''.join(map(str, ds)), 5)
    return f(d[:4]) * 5 ** 9 + f(d[4:9]) * 625 + f(d[9:])

def load(N):
    return np.unpackbits(np.load(f'zerip_{N}.npy'))[:5 ** 13].astype(bool)

def planes(Z, L0):
    d0 = digits(L0); out = []
    for x in np.nonzero(Z)[0]:
        dx = digits(int(x))
        ok = True
        for k in range(1, 5):
            for t in range(5):
                if not Z[index(k * dx + t * d0)]: ok = False; break
            if not ok: break
        if ok: out.append(int(x))
    return out

def joint_exact(N, L0, L1):
    """Legge esatta di (L0, L1) su R1'(K), N = 5K + 4: dizionario (u, v) -> conteggio."""
    d0, d1 = digits(L0), digits(L1)
    cores = cores_upto(5, N)
    def hist_cores(maxs, a0, a1):
        H = defaultdict(lambda: np.zeros((5, 5), dtype=object))
        for s, c in cores:
            if s <= maxs:
                c = np.array(c[1:])
                H[s][int(a0 @ c) % 5, int(a1 @ c) % 5] += 1
        return H
    Hk = hist_cores(N, d0[:4], d1[:4])
    S3 = N // 5
    Hd = hist_cores(S3, d0[9:], d1[9:])
    cc = defaultdict(int)
    for s, c in cores:
        if s <= S3: cc[s] += 1
    tower = {0: 1}; sc = 25
    while sc <= S3:
        new = defaultdict(int)
        for i, x in tower.items():
            for j, y in cc.items():
                if i + j * sc <= S3: new[i + j * sc] += x * y
        tower = new; sc *= 25
    Hd2 = defaultdict(lambda: np.zeros((5, 5), dtype=object))
    for s, h in Hd.items():
        for i, x in tower.items():
            if s + i <= S3: Hd2[s + i] = Hd2[s + i] + x * h
    H0 = R.necklace_hist(N)
    Hb = defaultdict(lambda: np.zeros((5, 5), dtype=object))
    for n in range(1, N + 1):
        for k in range(1, N // n + 1):
            if (n * k) % 5 == 0: continue
            for r in zip(*np.nonzero(H0[k] != 0)):
                f = np.array([n % 5, k % 5, r[0], r[1], r[2]])
                Hb[n * k][int(d0[4:9] @ f) % 5, int(d1[4:9] @ f) % 5] += H0[k][r]
    def conv(h1, h2):
        out = np.zeros((5, 5), dtype=object)
        for u, v in itertools.product(range(5), repeat=2):
            if h1[u, v]:
                out += h1[u, v] * np.roll(np.roll(h2, u, 0), v, 1)
        return out
    tot = np.zeros((5, 5), dtype=object)
    for s3, hd in Hd2.items():
        for t, hb in Hb.items():
            s1 = N - 5 * s3 - t
            if s1 >= 0 and s1 in Hk:
                tot += conv(conv(Hk[s1], hb), hd)
    return tot
