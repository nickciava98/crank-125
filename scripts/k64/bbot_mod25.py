"""k64: fondo di B al livello 625, forme lineari MOD 25. F = a·c + b·d (mod 25), a, b ∈ (Z/25)^4, sulle coppie di 5-nuclei
(κ'', ρ0) di totale S. F equidistribuita mod 25 ⟺ Σ ζ25^{kF} = 0 per k = 1..24; i k multipli di 5 sono la condizione
mod 5 (F mod 5 negli zeri di bbot_plane), quindi si cercano i sollevamenti mod 25 delle 3 200 forme-zero mod 5:
625 × 625 sollevamenti ciascuna, test in F_p (p ≡ 1 mod 25), poi secondo primo e controllo esatto (tutti i k) in interi."""
import sys, itertools, numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
from ctk import cores_upto
from bbot_plane import zeros as zeros5
P25 = [(1048051, 197423), (1047751, 1013489)]
c4_25 = np.array(list(itertools.product(range(25), repeat=4)))
c4_5 = np.array(list(itertools.product(range(5), repeat=4)))
def idx25(v): return ((v[..., 0] * 25 + v[..., 1]) * 25 + v[..., 2]) * 25 + v[..., 3]
def tableA(S, p, g):
    cores = cores_upto(5, S)
    gp = np.array([pow(g, e, p) for e in range(25)], dtype=np.int64)
    A = np.zeros((25 ** 4, S + 1), np.int64)
    for s, c in cores: A[:, s] = (A[:, s] + gp[c4_25 @ np.array(c[1:]) % 25]) % p
    return A
def exact_law(S, a, b):
    cores = cores_upto(5, S)
    by = {}
    for s, c in cores: by.setdefault(s, []).append(np.array(c[1:]))
    h = np.zeros(25, dtype=object)
    for s in range(S + 1):
        for x in by.get(s, []):
            for y in by.get(S - s, []):
                h[(a @ x + b @ y) % 25] += 1
    return h
def run(S):
    Z5 = zeros5(S)
    base = list(zip(*np.nonzero(Z5)))
    lifts = None
    surv = []
    tabs = [tableA(S, p, g) for p, g in P25]
    for (ai, bi) in base:
        a0, b0 = c4_5[ai], c4_5[bi]
        La = idx25(a0[None, :] + 5 * c4_5)                 # 625 sollevamenti di a0
        Lb = idx25(b0[None, :] + 5 * c4_5)
        ok = np.ones((625, 625), bool)
        for (p, g), A in zip(P25, tabs):
            X = A[La].astype(np.float64)                   # (625, S+1)
            Y = A[Lb][:, ::-1].astype(np.float64)           # (625, S+1) con indice S - s
            M = np.zeros((625, 625))
            for s in range(S + 1): M = np.fmod(M + np.outer(X[:, s], Y[:, s]), p)
            ok &= (M == 0)
            if not ok.any(): break
        for i, j in zip(*np.nonzero(ok)):
            surv.append((tuple(a0 + 5 * c4_5[i]), tuple(b0 + 5 * c4_5[j])))
    good = []
    for a, b in surv:
        h = exact_law(S, np.array(a), np.array(b))
        if len(set(h.tolist())) == 1: good.append((a, b))
    print(f"S = {S}: forme-zero mod 5 {len(base)}, sollevamenti sopravvissuti in F_p {len(surv)}, equidistribuite mod 25 (esatto) {len(good)}", flush=True)
    return good
if __name__ == '__main__':
    res = {S: set(run(S)) for S in map(int, sys.argv[1:])}
    common = set.intersection(*res.values())
    print("comuni a tutti gli S:", len(common))
    for x in sorted(common)[:20]: print("  ", x)
