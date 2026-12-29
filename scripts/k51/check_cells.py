"""k51: controllo diretto della scomposizione cella = A_b ⊔ B a n = 24, 49: in ogni cella di Garvan (c1, c2) il numero di
partizioni con 5 ∤ w deve essere |A_b| e quello con 5 | w deve essere |B| (k51/scomp.py)."""
import sys
from collections import Counter
R = (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + "")
sys.path.insert(0, R + "/toolkit")
import ctk
for n in (24, 49):
    cnt = Counter()
    for lam in ctk.parts(n):
        lam = list(lam); w = sum(ctk.quotient_sizes(lam, 5))
        cnt[(ctk.garvan25(lam), w % 5 == 0)] += 1
    A = {cnt[(c, False)] for c in {k[0] for k in cnt}}; B = {cnt[(c, True)] for c in {k[0] for k in cnt}}
    print(f"n={n}: per cella, 5∤w: {sorted(A)}, 5|w: {sorted(B)}")
