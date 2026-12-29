"""k47: Teorema Sigma per t = 7 (crank di Garvan mod 49 su 49k+47) e t = 5 di controllo. Per n dato: il multinsieme
dei t-quozienti nella cella di Garvan (c1, c2) dipende solo da c2? E c3 sui t-nuclei è nulla (Lemma H0 per t)?"""
import sys
from collections import Counter, defaultdict
R = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R + "/toolkit")
import ctk
t = int(sys.argv[1]); cr = ctk.garvan49 if t == 7 else ctk.garvan25
for n in map(int, sys.argv[2:]):
    cells = defaultdict(Counter); tot = 0
    for lam in ctk.parts(n):
        lam = list(lam); _, Q = ctk.abacus(lam, t)
        cells[cr(lam)][tuple(Q)] += 1; tot += 1
    ok = all(cells[(a, b)] == cells[(0, b)] for a in range(t) for b in range(t))
    sizes = {sum(v.values()) for v in cells.values()}
    print(f"t={t} n={n}: p(n)={tot}, celle {len(cells)} di taglie {sorted(sizes)}; quozienti per cella dipendono solo da c2: {ok}", flush=True)
H = Counter(ctk.garvan_c3(list(ctk.from_abacus(list(c), [()] * t, t)), t) for size, c in ctk.cores_upto(t, 400))
print(f"t={t}: c3 sui t-nuclei di taglia <= 400: {dict(H)}")
