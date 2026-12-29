"""k56: famiglia T_core sul modello disaccoppiato Y_N = {(kappa', Q) : |kappa'| + |Q| = N} (vedi third.py):
s = a.c(kappa') + sum_i beta_i |Q_i| (mod 5), a in (Z/5)^4 sulle cariche c_1..c_4 del nucleo ridotto kappa' (non solo il
suo crank di GKS), beta in (Z/5)^5. Legge: [x^N] C_a(x) prod_i P(w^{beta_i} x), dipende da a e dal multinsieme di beta.
Fase 1: (a, multinsieme) uniformi ai bersagli N = 14, 19, 24; periodicita' (anche a N = 4, 9); fase 2: piani.
Uso: third_core.py"""
import sys, itertools
import numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "/toolkit"))
import ctk
NS = [14, 19, 24]
D = max(NS)
p = [0] * (D + 1)
for m in range(D + 1):
    p[m] = sum(1 for _ in ctk.parts(m))
KC = np.zeros((D + 1, 625), np.int64)  # nuclei per taglia e cariche mod 5 (c1..c4)
for s, c in ctk.cores_upto(5, D):
    idx = 0
    for v in c[1:]:
        idx = idx * 5 + v % 5
    KC[s, idx] += 1
CH = np.array(list(itertools.product(range(5), repeat=4)))


def core_series(a):
    S = np.zeros((D + 1, 5), np.int64)
    ph = (CH @ np.array(a)) % 5
    for r in range(5):
        S[:, r] = KC[:, ph == r].sum(1)
    return S


def pser(b):
    S = np.zeros((D + 1, 5), np.int64)
    for m in range(D + 1):
        S[m, (b * m) % 5] = p[m]
    return S


def mul(A, B):
    C = np.zeros((D + 1, 5), np.int64)
    for u in range(5):
        for v in range(5):
            C[:, (u + v) % 5] += np.convolve(A[:, u], B[:, v])[:D + 1]
    return C


def unif(G, Ns):
    return all(len(set(G[N].tolist())) == 1 for N in Ns)


PS = {b: pser(b) for b in range(5)}
CS = {tuple(a): core_series(tuple(a)) for a in CH}
good, per = [], 0
for ms in itertools.combinations_with_replacement(range(5), 5):
    Q = PS[ms[0]]
    for b in ms[1:]:
        Q = mul(Q, PS[b])
    for a in CS:
        if a == (0, 0, 0, 0) and ms == (0,) * 5:
            continue
        G = mul(CS[a], Q)
        if unif(G, NS):
            good.append((a, ms))
            per += unif(G, [4, 9])
print(f"(a, multinsieme) provati {625 * 126 - 1}; uniformi ai bersagli: {len(good)}; anche a N = 4, 9: {per}")
print("  con a != 0:", sum(1 for a, _ in good if any(a)), [g for g in good if any(g[0])][:8])
if per == len(good):
    print("  nessun piano: ostruzione di periodicita' (|Y_4| = 315 non multiplo di 25)")
    raise SystemExit(0)
gs = set(good)
def isg(a, beta):
    return (tuple(a), tuple(sorted(beta))) in gs
arrs = set()
for a, ms in good:
    for perm in set(itertools.permutations(ms)):
        arrs.add((a, perm))
planes = 0
for a, ms in good:
    for a2, b2 in arrs:
        ok = True
        for c in range(1, 5):
            aa = tuple((x + c * y) % 5 for x, y in zip(a, a2)); bb = tuple((x + c * y) % 5 for x, y in zip(ms, b2))
            if (not any(aa) and not any(bb)) or not isg(aa, bb):
                ok = False; break
        planes += ok
print("  piani:", planes)
