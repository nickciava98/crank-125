"""Row 6: Theorem G (statistics s = a.c + b.m, linear in the GKS data) at the modulus t^3, by levels t, t^2, t^3.
c = charges of the t-core (sum 0, a_0 = 0), m_i = sizes of the t-quotient components.
V(a, b) = sum_j T_a[j] P_b[j], T_a[j] = sum over cores of size n - t j of w^(a.c), P_b[j] = [y^j] prod_i P(w^(b_i) y).
Level L: all (a mod L, multiset b mod L) lifting the survivors of level L/t; V computed in F_P (P = 1 mod t^3,
P < 2^21, float64 BLAS exact). A nonzero value in F_P proves V != 0; zeros in F_P are kept (superset of true zeros).
Usage: g3.py t n [maxlevel]      (t = 5, n = 124 is the control: Theorem G gives 2860 / 480000 / 0)"""
import sys, os, itertools, subprocess, time, pickle
import numpy as np
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
t, n = int(sys.argv[1]), int(sys.argv[2]); maxlev = int(sys.argv[3]) if len(sys.argv) > 3 else 3
J = n // t; T3 = t ** 3; NB = t ** (t - 1)


def isprime(p):
    if p < 2: return False
    i = 2
    while i * i <= p:
        if p % i == 0: return False
        i += 1
    return True


P = (2 ** 21) // T3 * T3 + 1
while not isprime(P): P -= T3
g = next(pow(h, (P - 1) // T3, P) for h in range(2, 1000) if pow(pow(h, (P - 1) // T3, P), T3 // t, P) != 1)
print(f"t={t} n={n} P={P} g={g} J={J}", flush=True)
pmod = [1] + [0] * J
for k in range(1, J + 1):
    for i in range(k, J + 1): pmod[i] += pmod[i - k]
pmod = np.array([x % P for x in pmod], dtype=np.int64)


def dft(G, L):
    """G: (J+1, t, ..., t) array of values per bin v = c mod t; returns H with H[..., alpha] = sum_v G[v] z^(alpha.v),
    z = g^(T3/t) a primitive t-th root.  Axes in the same layout as the bins."""
    z = pow(g, T3 // t, P)
    W = np.array([[pow(z, (x * y) % t, P) for y in range(t)] for x in range(t)], dtype=np.int64)
    H = G.reshape((J + 1,) + (t,) * (t - 1)) % P
    for ax in range(1, t):
        H = np.moveaxis(np.tensordot(H, W, axes=([ax], [1])) % P, -1, ax)
    return H.reshape(J + 1, NB)


def alpha_of(u):
    """bin/frequency index -> (a_1..a_{t-1})"""
    out = []
    for k in range(1, t):
        out.append(u % t); u //= t
    return tuple(out)


ALPHAS = [alpha_of(u) for u in range(NB)]


def pb_table(msets, L):
    """P_b[j] for multisets b mod L (values in w^(T3/L))."""
    zL = pow(g, T3 // L, P)
    cache = {}
    def F(x):
        if x not in cache:
            ex = np.array([pow(zL, (x * m) % L, P) for m in range(J + 1)], dtype=np.int64)
            cache[x] = pmod * ex % P
        return cache[x]
    out = np.zeros((len(msets), J + 1), dtype=np.int64)
    for i, b in enumerate(msets):
        acc = np.zeros(J + 1, dtype=np.int64); acc[0] = 1
        for x in b:
            acc = np.convolve(acc, F(x))[:J + 1] % P
        out[i] = acc
    return out


def zeros_of(T, Pm, block=4096):
    """indices (ia, ib) with (T @ Pm^T) = 0 mod P"""
    Tf = T.astype(np.float64); Pf = Pm.astype(np.float64).T
    res = []
    for r0 in range(0, T.shape[0], block):
        R = np.fmod(Tf[r0:r0 + block] @ Pf, P)
        ia, ib = np.nonzero(R == 0)
        res.extend(zip((ia + r0).tolist(), ib.tolist()))
    return res


def char_table(a, L):
    """G[j][v] = sum over cores in bin v of w_L^(a.c), a = (a_1..a_{t-1}) mod L (w_L = g^(T3/L))."""
    fn = os.path.join(HERE, f"char_{os.getpid()}.bin")
    gL = pow(g, T3 // L, P)
    subprocess.run([os.path.join(HERE, "cores_t"), "char", str(t), str(n), str(L), str(P), str(gL),
                    ",".join(map(str, a)), fn], check=True, capture_output=True)
    G = np.fromfile(fn, dtype=np.uint32).astype(np.int64).reshape(J + 1, NB); os.remove(fn)
    return G


t0 = time.time()
cnt = np.fromfile(os.path.join(HERE, f"cnt_{t}_{n}.bin"), dtype=np.uint32).astype(np.int64).reshape(J + 1, NB)
T1 = dft(cnt, t).T.copy()                          # (NB a's, J+1)
B1 = list(itertools.combinations_with_replacement(range(t), t))
Z = zeros_of(T1, pb_table(B1, t))
S = defaultdict(set)
for ia, ib in Z: S[ALPHAS[ia]].add(B1[ib])
npairs = sum(len(v) for v in S.values())
print(f"level {t}: {npairs} zero pairs (a mod {t}, multiset b) over {len(S)} a's  [{time.time() - t0:.0f}s]", flush=True)
pickle.dump(dict(S), open(os.path.join(HERE, f"g3_{t}_{n}_L{t}.pkl"), "wb"))
L = t
for lev in range(2, maxlev + 1):
    L2 = L * t
    S2 = defaultdict(set); tested = 0
    for a0, bs in sorted(S.items()):
        G = char_table(a0, L2)                    # w_{L2}^(a0.c) per bin
        H = dft(G, L2).T.copy()                   # row alpha: T_{a0 + L alpha}
        lifts = sorted({tuple(sorted((x + L * d) % L2 for x, d in zip(b, db)))
                        for b in bs for db in itertools.product(range(t), repeat=t)})
        tested += NB * len(lifts)
        for k0 in range(0, len(lifts), 20000):
            chunk = lifts[k0:k0 + 20000]
            for ia, ib in zeros_of(H, pb_table(chunk, L2)):
                a2 = tuple((x + L * y) % L2 for x, y in zip(a0, ALPHAS[ia]))
                S2[a2].add(chunk[ib])
    npairs = sum(len(v) for v in S2.values())
    print(f"level {L2}: {npairs} zero pairs over {len(S2)} a's ({tested} pairs tested)  [{time.time() - t0:.0f}s]",
          flush=True)
    pickle.dump(dict(S2), open(os.path.join(HERE, f"g3_{t}_{n}_L{L2}.pkl"), "wb"))
    S, L = S2, L2
    if not S: break
print("done", flush=True)
