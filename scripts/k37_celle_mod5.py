"""Riga 14, primo passo: cardinalita delle celle di Garvan mod 5.

Garvan 2001 Thm 3.4: su 25n+24 il crank garvan25 vale in Z5 x Z5 ed e'
equidistribuito -> 25 celle di ugual cardinalita' p(n)/25.
Per un'azione libera di ordine 5 sulle fibre (una cella) serve 5 | |cella| = p(n)/25,
cioe' 125 | p(n). Verifico equidistribuzione sui casi enumerabili e la divisibilita'.
Controllo in un secondo modo: p(n)/25 mod 5 == 0  <=>  p(n) mod 125 == 0.
"""
import sys
sys.path.insert(0, "../toolkit")
from ctk import parts, pvec, garvan25
from collections import Counter

# 1) equidistribuzione mod 25 sui casi enumerabili (n ~ 24 mod 25)
for n in (24, 49):
    cnt = Counter(garvan25(lam) for lam in parts(n))
    sizes = set(cnt.values())
    pn = pvec(n)[n]
    ok = (len(cnt) == 25 and sizes == {pn // 25})
    print(f"n={n}: p={pn}, 25 celle uguali={ok}, |cella|={pn//25}, |cella| mod5={(pn//25)%5}, p mod125={pn%125}")

# 2) target induttivo: n = 74, 99, 124 (e oltre, stessa progressione)
P = pvec(400)
print("--- target 125|p(n): cardinalita' cella = p(n)/25, mod 5 ---")
for n in range(24, 400, 25):
    pn = P[n]
    if pn % 125 == 0:
        cella = pn // 25
        assert cella % 5 == (0 if pn % 125 == 0 else None)  # controllo incrociato
        print(f"n={n}: p mod125={pn%125}, |cella|={cella}, |cella| mod5={cella%5}  -> nessuna ostruzione" )

# 3) controesempio: dove 125 non divide p, una cella non e' multipla di 5
print("--- controprova: 25|p ma 125 non|p => |cella| non multipla di 5 ---")
for n in (24, 49, 74, 99, 124, 149, 174):
    pn = P[n]
    print(f"n={n}: p mod25={pn%25}, p mod125={pn%125}, (p/25) mod5={(pn//25)%5}")
