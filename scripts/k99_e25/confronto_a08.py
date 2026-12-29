# Riga 24: confronto fra sigma_25 dell'articolo e la variante di a08/a09 (crank normalizzato kappa' = 2 kappa + 4,
# coordinate alpha di GKS90 §2). Atteso: sigma_a08 = 5 phi(x) + y se 5 non divide |Q|, 5 phi(x) + phi(y) se 5 | |Q|,
# con sigma_art = 5x + y e phi(x) = 2x + 4 mod 5. Controllo su tutte le partizioni di 24 e 49.
import sys
sys.path.insert(0, '..')
from a08_mod25 import sigma25 as sig_a08
from clib import abacus
from sigma25_articolo import sigma25 as sig_art, parts

phi = lambda x: (2 * x + 4) % 5
bad = tot = 0
for n in (24, 49):
    for lam in parts(n, n):
        x, y = divmod(sig_art(lam), 5)
        S = sum(sum(q) for q in abacus(lam)[1])
        exp = 5 * phi(x) + (phi(y) if S % 5 == 0 else y)
        tot += 1
        bad += exp != sig_a08(lam)
print('partizioni', tot, 'discordanze', bad)
