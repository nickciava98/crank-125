"""k56: istogramma (cella di Garvan, x) a n piccoli con il toolkit (riferimento indipendente da k39.c), nello stesso
formato di H74.bin (cella g1*5 + g2, x in base 5 con c1 piu' significativo). Uso: gks_small.py n out.bin"""
import sys
import numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "/toolkit"))
import ctk
n = int(sys.argv[1])
H = np.zeros((25, 5 ** 9), np.uint32)
for lam in ctk.parts(n):
    lam = list(lam)
    g1, g2 = ctk.garvan25(lam)
    c, quo = ctk.abacus(lam, 5)
    m = [sum(q) for q in quo]
    x = [v % 5 for v in c[1:]] + [v % 5 for v in m]
    idx = 0
    for v in x:
        idx = idx * 5 + v
    H[g1 * 5 + g2, idx] += 1
H.tofile(sys.argv[2])
print(n, int(H.sum()))
