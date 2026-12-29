"""Riga 14, prova del metodo 5 -> 25.

Su 25n+24 (che e' anche 5m+4) abbiamo sia GKS mod 5 (g5, 5 celle) sia Garvan mod 25
(garvan25, 25 celle). Il passo induttivo 5->25 e': dentro ogni cella GKS, una
Z/5-raffinazione choice-free che produce le 5 sottoclassi mod 25.
Domanda decisiva: garvan25 raffina g5? cioe' g5 e' funzione di garvan25?
Se si', il passo 5->25 = "aggiungi la seconda coordinata di garvan25 come raffinazione
Z/5 dentro la cella GKS" (criterio S: statistica, non azione con scelte).
Controllo in un secondo modo: per ogni valore di garvan25 l'insieme dei g5 osservati
deve essere un singoletto (raffinazione) e ogni fibra equidistribuita.
"""
import sys
sys.path.insert(0, "../toolkit")
from ctk import parts, pvec, garvan25, gks_crank
from collections import defaultdict, Counter

for n in (24, 49):
    byg25 = defaultdict(set)   # valore garvan25 -> insieme g5
    cells25 = Counter()
    cells5 = Counter()
    joint = Counter()
    for lam in parts(n):
        g25 = garvan25(lam)
        g5 = gks_crank(lam, 5) % 5
        # RN-002: la 1a coordinata di garvan25 e' GKS-5 a meno di lineare (c1 = 2*g5)
        assert g25[0] == (2 * g5) % 5, (g25, g5, lam)
        byg25[g25].add(g5)
        cells25[g25] += 1
        cells5[g5] += 1
        joint[(g5, g25)] += 1
    raffina = all(len(s) == 1 for s in byg25.values())
    pn = pvec(n)[n]
    # dentro ogni cella g5: quante classi garvan25 e con che taglia
    perg5 = defaultdict(Counter)
    for (g5, g25), c in joint.items():
        perg5[g5][g25] = c
    sub_ok = all(len(perg5[g5]) == 5 and len(set(perg5[g5].values())) == 1 for g5 in range(5))
    print(f"n={n}: garvan25 raffina GKS5 = {raffina}; "
          f"5 celle g5 di {pn//5}; ogni cella g5 -> 5 sottocelle g25 uguali di {pn//25} = {sub_ok}")
