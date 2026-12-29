"""k51 (RN-002 di adversarial review): prova end-to-end della terza coordinata sulla parte 5 | w della cella di Garvan, su
partizioni VERE. Per n = 25M + 24: lambda = (kappa, Q) con 5 | |Q| (costruita con ctk.from_abacus), cella = garvan25(lambda)
calcolata sulla partizione; kappa'' = gamma^2(kappa) (gamma = inversa delle theta_i di GKS, toolkit/theta_iter.py);
t = statistica del Teorema B su (kappa'', Q) (k51/bcrank.py: rotazione del primo quoziente non costante, al fondo
f(kappa'', rho0)). Atteso: in ogni cella le 5 classi di t sono uguali (|B|/5)."""
import sys
from collections import Counter
R0 = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R0 + "/toolkit"); sys.path.insert(0, R0 + "/scripts/k51")
import ctk, theta_iter as TI
import bcrank as BC
n = int(sys.argv[1]); M = (n - 24) // 25
cores = {}
for s, c in ctk.cores_upto(5, n):
    k = ctk.from_abacus(list(c), [()] * 5, 5)
    cores.setdefault(s, []).append((list(c), k))
nv2core = {TI.nvec(k): k for S in cores.values() for _, k in S}
gamma = {}
for s, L in cores.items():
    if 5 * s + 4 > n: continue
    for _, k in L:
        for th in TI.thetas(TI.nvec(k)):
            gamma[nv2core[th]] = k
def tuples(w):
    if w == 0:
        yield ((),) * 5; return
    def rec(i, left):
        if i == 4:
            for p in ctk.parts(left): yield (tuple(p),)
            return
        for a in range(left + 1):
            for p in ctk.parts(a):
                for rest in rec(i + 1, left - a): yield (tuple(p),) + rest
    yield from rec(0, w)
def tQ(k2, Q):
    Q = [tuple(q) for q in Q]
    if len(set(Q)) > 1: return BC.rot_stat(Q)
    return BC.t_stat(k2, Q[0])
cnt = Counter(); tot = 0
for w in range(0, (n - 24) // 5 + 1, 5):
    for c, k in cores.get(n - 5 * w, []):
        k2 = gamma[gamma[k]]
        for Q in tuples(w):
            lam = ctk.from_abacus(c, list(Q), 5)
            assert sum(lam) == n
            cnt[(ctk.garvan25(list(lam)), tQ(k2, Q))] += 1; tot += 1
vals = set(cnt.values())
print(f"n={n} (M={M}): partizioni con 5 | w: {tot}; classi (cella, t): {len(cnt)} di taglie {sorted(vals)}; uguali: {len(cnt) == 125 and len(vals) == 1}")
