"""k47: caso 5 | w del Lemma Sigma. Sui 5-nuclei di taglia = 24 mod 25, la coppia di Garvan (c1, d = r2 - r3) è una
funzione biiettiva della coppia GKS (kappa(c), kappa(mu_1)) del Lemma E25 (ramo F, a09_indipendente/common.py)?"""
import sys
from collections import defaultdict
R = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R + "/toolkit"); sys.path.insert(0, R + "/scripts/a09_indipendente")
import ctk, common
Nmax = int(sys.argv[1])
rel = defaultdict(set); inv = defaultdict(set); cnt = 0
for size, c in ctk.cores_upto(5, Nmax):
    if size % 25 != 24: continue
    kap = ctk.from_abacus(list(c), [()] * 5, 5)
    r = ctk.rvec(kap, 5)
    g = ((2*r[1] - r[2] + r[3] - 2*r[4]) % 5, (r[2] - r[3]) % 5)
    cc, _ = common.core_quotient(list(kap))
    k = common.kappa(tuple(cc)); k1 = common.kappa(common.L_of(tuple(cc)))
    rel[(k, k1)].add(g); inv[g].add((k, k1)); cnt += 1
print(f"nuclei di taglia = 24 mod 25, <= {Nmax}: {cnt}")
print("(c1,d) funzione di (kappa, kappa(mu1)):", all(len(v) == 1 for v in rel.values()), "| iniettiva:", all(len(v) == 1 for v in inv.values()), "| coppie:", len(rel))
if all(len(v) == 1 for v in rel.values()):
    for key in sorted(rel): print("  ", key, "->", next(iter(rel[key])))
