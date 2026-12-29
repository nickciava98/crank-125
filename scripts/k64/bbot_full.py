"""k64 (RN-001 di adversarial review, giro 61): il fondo di B come insieme intero, con le code. B_bot(K) = Σ_j F_j · {coppie di totale
K − 25j}, F_j = [q^j] F(q) (F = Π C(q^{25^i}): F_0 = 1, F_1 = 1, F_2 = 2, …). Una statistica sulle cariche (κ'', ρ0) è
equidistribuita sul fondo se Σ_j F_j S_{K−25j}(φ) = 0. Famiglie: lineare nelle 8 cariche (bbot_plane) e «seconda cifra»
(bbot_digit, 10 dimensioni). Zeri della somma pesata in due primi, poi piani."""
import sys, itertools, numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
from ctk import cores_upto
import bbot_digit as D
PR = D.PRIMES
def weighted_zeros(K, digit):
    cores = cores_upto(5, K)
    cnt = [0] * (K // 25 + 1)
    for s, _ in cores:
        if s <= K // 25: cnt[s] += 1
    F = [1] + [0] * (K // 25)                    # F(q) = C(q) F(q^25) troncata a K // 25 (< 25: F = C)
    for j in range(1, K // 25 + 1): F[j] = cnt[j]
    coef = D.coef if digit else np.array(list(itertools.product(range(5), repeat=4)))
    nf = len(coef)
    Z = np.ones((nf, nf), bool)
    for p, g in PR:
        gp = np.array([pow(g, e, p) for e in range(5)], dtype=np.int64)
        T = np.zeros((nf, K + 1), np.int64)
        for s, c in cores:
            delta = ((s - sum(i * c[i] for i in range(5))) // 5) % 5
            v = np.array(([delta] if digit else []) + list(c[1:]))
            T[:, s] = (T[:, s] + gp[coef @ v % 5]) % p
        tot = np.zeros((nf, nf))
        for j, w in enumerate(F):
            S = K - 25 * j
            if w == 0 or S < 0: continue
            X = T[:, :S + 1].astype(np.float64); Y = T[:, S::-1].astype(np.float64)
            M = np.zeros((nf, nf))
            for s in range(S + 1): M = np.fmod(M + np.outer(X[:, s], Y[:, s]), p)
            tot = np.fmod(tot + (w % p) * M, p)
        Z &= (tot == 0)
    Z[0, 0] = False
    return Z, coef
def planes(Z, coef):
    dim = coef.shape[1] * 2
    V = np.array([np.concatenate([coef[i], coef[j]]) for i, j in zip(*np.nonzero(Z))])
    W = 5 ** np.arange(dim - 1, -1, -1)
    Zb = np.zeros(5 ** dim, bool); Zb[V @ W] = True
    Lr = np.unique(np.array([r * pow(int(r[np.nonzero(r)[0][0]]), -1, 5) % 5 for r in V]), axis=0)
    npl = 0
    for a in Lr:
        ok = np.ones(len(Lr), bool)
        for x in range(5):
            for y in range(1, 5): ok &= Zb[((x * a[None, :] + y * Lr) % 5) @ W]
        npl += int(ok.sum())          # a stesso non passa: x = −y dà il vettore nullo
    return len(V), len(Lr), npl
for K in map(int, sys.argv[1:]):
    for digit in (False, True):
        Z, coef = weighted_zeros(K, digit)
        nz, nl, npl = planes(Z, coef)
        print(f"K = {K} ({'seconda cifra' if digit else 'lineare'}), fondo intero con le code: zeri {nz}, rette {nl}, coppie di rette in un piano {npl}", flush=True)
