"""k51: la statistica t su B_fixed(M) = {(k, R): k 5-nucleo, R partizione, |k| + |R| = M} (e quindi su B):
R -> (rho0, S) nucleo e quoziente; se S non e' costante, t = k^{-1} sum_{i: S_i = S*} i (S* il componente minimo in ordine
lessicografico, k la sua molteplicita'); se S = (T,...,T) si ripete su T; al fondo (k, rho0, rho1, ...) con quozienti vuoti,
t = f(k, rho0), f la statistica dell'isometria di ordine 5 sulle coppie di nuclei (pair_isom.py, classe |k|+|rho0| mod 5).
Verifica: t equidistribuita mod 5 su B_fixed(M) per i M dati (M = 3 mod 5 e anche 2, 4)."""
import sys, itertools
import numpy as np
from fractions import Fraction as Fr
R0 = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R0 + "/toolkit")
import ctk
def Qc(c): return Fr(5, 2) * sum(x * x for x in c) + sum(i * x for i, x in enumerate(c))
def Qx(x): return sum(Qc([-sum(blk)] + list(blk)) for blk in (x[:4], x[4:]))
PAIR = {}
for res in (2, 3, 4):
    v = np.load(f"k51/pair_isom_good_{res}.npy")[0]
    f = v[72:80]
    lin = []
    for i in range(8):
        e = [0] * 8; e[i] = 1; lin.append(int(Qx(e) - Qx([-u for u in e])) // 2 % 5)
    piv = next(i for i in range(8) if lin[i]); inv = pow(lin[piv], -1, 5)
    B = np.zeros((8, 8), dtype=np.int64)
    for i in range(8):
        if i == piv: B[piv, i] = 5
        else: B[i, i] = 1; B[piv, i] = (-lin[i] * inv) % 5
    x0 = next(np.array(u) for u in itertools.product(range(5), repeat=8) if Qx(u).denominator == 1 and int(Qx(u)) % 5 == res)
    PAIR[res] = (f, np.linalg.inv(B), x0)
def charges(lam):
    c, _ = ctk.abacus(list(lam), 5)
    return list(c)
def fpair(k, rho):
    res = (sum(k) + sum(rho)) % 5
    f, Binv, x0 = PAIR[res]
    x = np.array(charges(k)[1:] + charges(rho)[1:])
    z = np.rint(Binv @ (x - x0)).astype(np.int64)
    return int(f @ z) % 5
def rot_stat(S):
    S = [tuple(s) for s in S]
    m = min(S); k = S.count(m)
    return (pow(k, -1, 5) * sum(i for i, s in enumerate(S) if s == m)) % 5
def t_stat(k, R):
    rho0 = ctk.core(list(R), 5)
    while True:
        _, S = ctk.abacus(list(R), 5)
        S = [tuple(s) for s in S]
        if len(set(S)) > 1: return rot_stat(S)
        if not S[0]: return fpair(k, rho0)
        R = S[0]   # quoziente costante (T,...,T): si scende su T; la coppia terminale resta (k, rho0)
if __name__ == "__main__":
    for M in map(int, sys.argv[1:]):
        cnt = [0] * 5
        for s, c in ctk.cores_upto(5, M):
            k = ctk.from_abacus(list(c), [()] * 5, 5)
            for R in ctk.parts(M - s):
                cnt[t_stat(k, R)] += 1
        print(f"M={M}: |B_fixed| = {sum(cnt)}, classi di t: {cnt}, equidistribuita: {len(set(cnt)) == 1}", flush=True)
