"""k47: le 120 permutazioni delle coordinate alpha di GKS (c = sum alpha_i V_i, sum alpha = 1) sui 5-nuclei di
taglia = 4 mod 5: quali conservano la taglia, e come spostano c1, s, d = r2-r3, h = c3(kappa)?"""
import itertools
import sys
from collections import Counter, defaultdict
R = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R + "/toolkit"); sys.path.insert(0, R + "/scripts/a09_indipendente"); sys.path.insert(0, R + "/scripts/k47")
import ctk, common
from beta_celle import stats

V = common.V
def to_c(al):
    return tuple(sum(al[i] * V[i][k] for i in range(5)) for k in range(5))
cores = []
for size, c in ctk.cores_upto(5, int(sys.argv[1])):
    if size % 5 != 4: continue
    kap = ctk.from_abacus(list(c), [()] * 5, 5)
    cc, _ = common.core_quotient(list(kap))
    al = common.alpha(cc)
    cores.append((c, al, stats(c)))
def ctk_charges(cc):
    return tuple(ctk.abacus(ctk.from_abacus(list(cc), [()] * 5, 5), 5)[0])
for perm in itertools.permutations(range(5)):
    sh = defaultdict(set); ok = True
    for c, al, S0 in cores:
        ap = [al[perm[i]] for i in range(5)]
        S1 = stats(ctk_charges(to_c(ap)))
        if S1[0] != S0[0]: ok = False; break
        w = ((24 - S0[0]) // 5) % 5
        case0 = (S0[2] + w) % 5 == 0
        sh["c1"].add(((S1[1] - S0[1]) % 5, S0[1]))
        sh["s"].add((S1[2] - S0[2]) % 5)
        if case0: sh["d0"].add(((S1[3] - S0[3]) % 5, S0[1]))
        else: sh["h"].add(((S1[4] - S0[4]) % 5, S0[1]))
    if not ok: continue
    print(perm, "c1 shift per c1:", sorted(sh["c1"]), "| s:", sorted(sh["s"]), "| d (case0) per c1:", sorted(sh["d0"]), "| h per c1:", sorted(sh["h"]))
