"""k55: fibre del terminale X'_S sopra un componente fissato. Per j in {kappa', rho_0..rho_4} e per ogni taglia a del
componente j (residuo <= 3), la fibra F_j(a) = elementi di X'_S con il componente j uguale a un nucleo fissato di taglia a
(la cardinalita' non dipende dal nucleo, solo da a). Un'azione libera di Z/5 su X'_S che conserva il componente j
dovrebbe essere libera su ogni fibra: se F_j(a) non e' multiplo di 5 per qualche a, nessuna tale azione esiste a quel S
(di nessun tipo: affine o no). Conteggi per convoluzione esatta sui nuclei veri.
Uso: python k55/fibre.py S [S ...]"""
import sys
from collections import defaultdict
sys.path.insert(0, "../toolkit")
import ctk
Ss = [int(a) for a in sys.argv[1:]]
Smax = max(Ss)
cnt = [0] * (Smax + 1)
for s, c in ctk.cores_upto(5, Smax):
    if s % 5 != 4: cnt[s] += 1


def rho_gf(skip):
    """GF dei rho_i (i != skip) per (totale, mu parziale mod 5)."""
    G = {(0, 0): 1}
    for i in range(5):
        if i == skip: continue
        H = defaultdict(int)
        for (m, mu), v in G.items():
            for k in range(Smax + 1 - m):
                if cnt[k]: H[(m + k, (mu + i * k) % 5)] += v * cnt[k]
        G = H
    return G


full = rho_gf(None); part = {j: rho_gf(j) for j in range(5)}
for S in Ss:
    print(f"S = {S}:")
    # kappa' fissato di taglia a: rho con totale S - a, mu = 0
    bad = [(a, full.get((S - a, 0), 0) % 5) for a in range(S + 1) if cnt[a] and full.get((S - a, 0), 0) % 5]
    print(f"  kappa' fisso: taglie a con fibra non multipla di 5: {len(bad)} (prime: {bad[:6]})")
    for j in range(5):
        bad = []
        for a in range(S + 1):
            if not cnt[a]: continue
            # rho_j fissato di taglia a: kappa' (taglia b) + altri rho con totale S - a - b e mu = -j a
            n = sum(cnt[b] * part[j].get((S - a - b, (-j * a) % 5), 0) for b in range(S - a + 1))
            if n % 5: bad.append((a, n % 5))
        print(f"  rho_{j} fisso: taglie a con fibra non multipla di 5: {len(bad)} (prime: {bad[:6]})")
# fibre per la sola taglia del componente: (numero di nuclei di taglia a) x F_j(a)
for S in Ss:
    for j in ["kappa'"] + list(range(5)):
        bad = []
        for a in range(S + 1):
            if not cnt[a]: continue
            if j == "kappa'": n = full.get((S - a, 0), 0)
            else: n = sum(cnt[b] * part[j].get((S - a - b, (-j * a) % 5), 0) for b in range(S - a + 1))
            if (cnt[a] * n) % 5: bad.append((a, cnt[a] * n % 5))
        print(f"S = {S}, taglia di {j if j == chr(107) + 'appa' + chr(39) else 'rho_' + str(j)} conservata: taglie con fibra non multipla di 5: {len(bad)} (prime {bad[:4]})")
