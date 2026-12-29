"""k47: la c3 di Garvan (e quindi la cella garvan25) dipende da lambda solo tramite (5-nucleo, taglie del
5-quoziente)? E c3 - sum_i i*m_i mod 5 dipende solo dal nucleo? Enumerazione esatta a n dati."""
import sys
from collections import defaultdict
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "/toolkit"))
import ctk

for n in map(int, sys.argv[1:]):
    byKM = defaultdict(set); byK = defaultdict(set); cellKM = defaultdict(set)
    for lam in ctk.parts(n):
        lam = list(lam)
        kap = tuple(ctk.core(lam, 5)); m = tuple(ctk.quotient_sizes(lam, 5))
        c3 = ctk.garvan_c3(lam, 5)
        byKM[(kap, m)].add(c3)
        byK[kap].add((c3 - sum(i * m[i] for i in range(5))) % 5)
        cellKM[(kap, m)].add(ctk.garvan25(lam))
    print(f"n={n}: coppie (nucleo,m)={len(byKM)}; c3 funzione di (nucleo,m): {all(len(v)==1 for v in byKM.values())}; "
          f"cella garvan25 funzione di (nucleo,m): {all(len(v)==1 for v in cellKM.values())}; "
          f"c3 - sum i*m_i funzione del solo nucleo: {all(len(v)==1 for v in byK.values())}", flush=True)
