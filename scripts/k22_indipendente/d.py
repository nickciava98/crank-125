import itertools
from collections import Counter
import numpy as np
from base import *

P = 11
t = 11


def rref(M):
    M = [list(map(lambda x: x % P, row)) for row in M]
    rows, cols = len(M), len(M[0])
    piv = []
    r = 0
    for c in range(cols):
        pr = next((i for i in range(r, rows) if M[i][c]), None)
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        inv = pow(M[r][c], -1, P)
        M[r] = [x * inv % P for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % P for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == rows:
            break
    return M[:r], piv


def nullspace(M):
    """right kernel basis of M (rows x cols) over F_P"""
    cols = len(M[0])
    E, piv = rref(M)
    free = [c for c in range(cols) if c not in piv]
    basis = []
    for f in free:
        v = [0] * cols
        v[f] = 1
        for i, pc in enumerate(piv):
            v[pc] = (-E[i][f]) % P
        basis.append(v)
    return basis


# 11-cores of 6, 17, 28 and their weights
weighted = {}
for n in (6, 17, 28):
    lst = []
    for s in range(n // t + 1):
        w = tuples_count(t, s)
        cs = [lam for lam in partitions(n - t * s) if is_core(lam, t)]
        for lam in cs:
            lst.append((rvec(lam, t), w))
    assert sum(w for _, w in lst) == p(n)
    weighted[n] = lst
    print(f"n={n}: {len(lst)} coppie (nucleo, peso), peso totale {sum(w for _, w in lst)} = p({n})")
# brute check of core/quotient bijection for t=11 up to 30
for n in range(31):
    assert p(n) == sum(sum(1 for l in partitions(n - t * s) if is_core(l, t)) * tuples_count(t, s) for s in range(n // t + 1))
print("p(n) = sum nuclei11(n-11s)*N11(s) verificata n<=30")


def equi(u, n):
    cnt = [0] * P
    for r, w in weighted[n]:
        cnt[sum(a * b for a, b in zip(u, r)) % P] += w
    return len(set(cnt)) == 1


Rm = [r for r, w in weighted[6]]  # 11 cores of 6, weight 1
assert all(w == 1 for r, w in weighted[6]) and len(Rm) == 11
rank = len(rref(Rm)[0])
K = nullspace(Rm)
print(f"matrice r-vettori dei nuclei di 6: rango {rank}, nucleo destro dim {len(K)}")
# left kernel H: H R = 0  <=> R^T h = 0
H = nullspace([list(col) for col in zip(*Rm)])
H = np.array(H, dtype=np.int64)
Rnp = np.array(Rm, dtype=np.int64)

# v = R u must be a permutation of F_11; normalise v[0]=0, v[1]=1 (u -> a u + b 1)
sols = []
others = list(range(2, 11))
perms = np.array(list(itertools.permutations(others)), dtype=np.int64)
V = np.concatenate([np.zeros((len(perms), 1), np.int64), np.ones((len(perms), 1), np.int64), perms], axis=1)
ok = np.all((V @ H.T) % P == 0, axis=1) if len(H) else np.ones(len(V), bool)
cand = V[ok]
print(f"permutazioni normalizzate compatibili con l'immagine di R: {len(cand)} su {len(V)}")
Ebig, piv = rref([list(r) + [0] for r in Rm])
for v in cand:
    aug = [list(Rm[i]) + [int(v[i])] for i in range(11)]
    E, pv = rref(aug)
    assert 11 not in pv
    u0 = [0] * 11
    for i, pc in enumerate(pv):
        u0[pc] = E[i][11]
    for coeffs in itertools.product(range(P), repeat=len(K)):
        u = [(u0[j] + sum(c * k[j] for c, k in zip(coeffs, K))) % P for j in range(11)]
        assert all(sum(a * b for a, b in zip(u, r)) % P == v[i] for i, r in enumerate(Rm))
        if equi(u, 17) and equi(u, 28):
            sols.append(u)
print(f"classi (mod scalari e +b(1..1)) equidistribuite su 6, 17, 28: {len(sols)}")
for u in sols:
    print("  rappresentante normalizzato:", u)

gks = [x % P for x in (0, -6, -4, -2, -2, -1, 1, 2, 2, 4, 6)]
print("GKS mod 11:", gks, " equi 6/17/28:", equi(gks, 6), equi(gks, 17), equi(gks, 28))
inclass = []
for u in sols:
    for a in range(1, P):
        for b in range(P):
            if [(a * x + b) % P for x in u] == gks:
                inclass.append((u, a, b))
print("GKS nella classe di:", inclass)

# independent sanity: count full solution set size directly by orbit closure
full = set()
for u in sols:
    for a in range(1, P):
        for b in range(P):
            w = tuple((a * x + b) % P for x in u)
            assert equi(w, 6) and equi(w, 17) and equi(w, 28)
            full.add(w)
print("numero totale di u in F_11^11 soluzioni:", len(full))
