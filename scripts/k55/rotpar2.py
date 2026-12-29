"""k55: rotazioni parziali su un sottospazio U di dimensione 1-3 (generalizza rotpar.py). pi = proiezione ortogonale su U
(prodotto euclideo delle cariche: la taglia e' (5/2)|c - p0|^2 - 1 con lo stesso p0 per ogni componente).
R_U(rho)_i = rho_i + pi(rho_{i-1} - rho_i). Dominio: pi(rho_{i-1} - rho_i) intero per ogni i, e
l(pi(sum_j (rho_j - rho_4))) = 0 mod 5 (conservazione di mu'). Su X'_S (S = 19): elementi su cui R_U e' libera e
l'immagine resta in X'; controlli di taglia e mu' sull'immagine di ogni elemento del dominio."""
import sys
from fractions import Fraction as F
from collections import Counter, defaultdict
sys.path.insert(0, "../toolkit")
import ctk
import sympy as sp

S = int(sys.argv[1]) if len(sys.argv) > 1 else 19
cores = [(s, tuple(c)) for s, c in ctk.cores_upto(5, S)]
size = {c: s for s, c in cores}
kap = Counter(s for s, c in cores if s % 5 != 4)
by = defaultdict(list)
for s, c in cores:
    if s % 5 != 4: by[s].append(c)
SUBS = {
    "A1: e0-e1": [(1, -1, 0, 0, 0)],
    "A1+A1: e0-e1, e2-e3": [(1, -1, 0, 0, 0), (0, 0, 1, -1, 0)],
    "A2: e0-e1, e1-e2": [(1, -1, 0, 0, 0), (0, 1, -1, 0, 0)],
    "l=0: e1-e2-e3+e4, e1+e4-2e0": [(0, 1, -1, -1, 1), (-2, 1, 0, 0, 1)],
    "A3: e0-e1, e1-e2, e2-e3": [(1, -1, 0, 0, 0), (0, 1, -1, 0, 0), (0, 0, 1, -1, 0)],
}
PI = {}
for name, B in SUBS.items():
    Bm = sp.Matrix(B).T
    P = Bm * (Bm.T * Bm).inv() * Bm.T
    PI[name] = [[F(int(sp.fraction(P[i, j])[0]), int(sp.fraction(P[i, j])[1])) for j in range(5)] for i in range(5)]
def proj(P, d): return [sum(P[i][j] * d[j] for j in range(5)) for i in range(5)]
def ell(c): return sum(i * x for i, x in enumerate(c))
tot = 0; free = Counter(); viol = Counter()
def rec(k, left, acc, mu):
    global tot
    if k == 5:
        if mu % 5 or not kap[left]: return
        w = kap[left]; tot += w
        for name, P in PI.items():
            moves = []
            for i in range(5):
                m = proj(P, [a - b for a, b in zip(acc[i - 1], acc[i])])
                if any(x.denominator != 1 for x in m): break
                moves.append([int(x) for x in m])
            else:
                sh = proj(P, [sum(acc[j][t] - acc[4][t] for j in range(5)) for t in range(5)])
                if any(x.denominator != 1 for x in sh) or ell([int(x) for x in sh]) % 5: continue
                if not any(any(m) for m in moves): continue
                u = [tuple(a + b for a, b in zip(acc[i], moves[i])) for i in range(5)]
                if any(x not in size for x in u) or sum(size[x] for x in u) != sum(size[x] for x in acc) \
                        or sum(i * size[x] for i, x in enumerate(u)) % 5: viol[name] += 1; continue
                if all(size[x] % 5 != 4 for x in u): free[name] += w
        return
    for s in range(left + 1):
        for c in by[s]:
            acc.append(c); rec(k + 1, left - s, acc, mu + k * s); acc.pop()
rec(0, S, [], 0)
print(f"S = {S}: |X'_S| = {tot}")
for name in SUBS:
    print(f"  U = {name}: R_U libera e dentro X' su {free[name]} elementi ({100 * free[name] / tot:.2f}%), violazioni {viol[name]}")
