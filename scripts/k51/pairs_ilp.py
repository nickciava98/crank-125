"""k51: funzioni ARBITRARIE g: (Z/5)^2 -> Z/5 di una coppia delle 10 coordinate, con la STESSA g a tutti gli n:
esiste g equidistribuita (5 classi di peso tot/5) su A_0 a n = 74, 99, 124 (marginali da a0_dft.py) e su B_fixed a
M = 8, 13, 18, 23, 28 (n = 224, 349, 474, 599, 724)? ILP esatto (scipy milp/HiGHS): z[y,v] binarie, sum_v z = 1,
per ogni istanza e colore sum_y M[y] z[y,v] = tot/5; simmetria dei colori: il valore piu' pesante della prima istanza ha
colore 0. Controllo positivo: la coppia (|R| mod 5, rank) sul pezzo |k| = 4 di B_fixed deve risultare fattibile."""
import itertools, sys
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix
R0 = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R0 + "/toolkit")
import ctk

def feasible(Ms):
    """Ms: lista di vettori di 25 pesi (uno per istanza). True/False/None."""
    nv = 125; A = lil_matrix((25 + 5 * len(Ms) + 1, nv)); lo = []; hi = []; row = 0
    for y in range(25):
        for v in range(5): A[row, 5 * y + v] = 1
        lo.append(1); hi.append(1); row += 1
    for M in Ms:
        t = int(sum(M))
        if t % 5: return False
        for v in range(5):
            for y in range(25):
                if M[y]: A[row, 5 * y + v] = int(M[y])
            lo.append(t // 5); hi.append(t // 5); row += 1
    y0 = int(np.argmax(Ms[0])); A[row, 5 * y0] = 1; lo.append(1); hi.append(1)
    res = milp(np.zeros(nv), constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=np.ones(nv),
               bounds=Bounds(0, 1), options={"time_limit": 60})
    if res.status == 0: return True
    if res.status == 2: return False
    return None

def bfixed_rows(M, piece=None):
    rows = []
    for s, c in ctk.cores_upto(5, M):
        if piece is not None and s % 5 not in piece: continue
        k = list(ctk.from_abacus(list(c), [()] * 5, 5)); r = ctk.rvec(k, 5)
        X = ((2 * r[1] - r[2] + r[3] - 2 * r[4]), s, len(k), ctk.rank(k), k[0] if k else 0)
        for l in ctk.parts(M - s):
            l = list(l); rows.append(X + (ctk.ag_crank(l), ctk.rank(l), len(l), l[0] if l else 0, M - s))
    return np.array(rows, dtype=np.int64) % 5

def margs(D):
    return [np.bincount(5 * D[:, i] + D[:, j], minlength=25) for i, j in itertools.combinations(range(10), 2)]

LB = ["c1", "|k|", "l(k)", "rank(k)", "l1(k)", "crank(R)", "rank(R)", "l(R)", "l1(R)", "|R|"]
LA = ["c1", "l(k')", "rank(k')", "|k'|", "S_rank", "S_crank", "S_l", "I_rank", "I_crank", "I_l"]
prs = list(itertools.combinations(range(10), 2))
# controllo positivo
P4 = [margs(bfixed_rows(M, (4,))) for M in (8, 13, 18)]
k = prs.index((6, 9))
print("controllo positivo (pezzo |k| = 4, coppia rank(R), |R|):", feasible([m[k] for m in P4]), flush=True)
for name, inst, lab in [("A_0", [np.load(f"k51/a0_pair_marg_{N}.npy") for N in (14, 19, 24)], LA),
                        ("B_fixed", [np.array(margs(bfixed_rows(M))) for M in (8, 13, 18, 23, 28)], LB)]:
    tally = {}
    for p, (i, j) in enumerate(prs):
        r = feasible([m[p] for m in inst])
        tally[r] = tally.get(r, 0) + 1
        if r is not False: print(f"  {name} ({lab[i]},{lab[j]}): {r}")
    print(f"{name}: coppie infeasible {tally.get(False, 0)}, feasible {tally.get(True, 0)}, non decise {tally.get(None, 0)} su 45", flush=True)
