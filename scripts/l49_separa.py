# Giro 7 (09/12/2026): criterio di separazione. Celle = orbite della finestra alpha. Una statistica r e' "separante"
# se le ordinate di ogni orbita hanno valori r distinti mod 5. Allora t(x) = i valori mancanti, assegnati in ordine
# alle parole escluse dell'orbita, e' un crank su E_n (sum_E zeta^t = -sum_P zeta^r = 0 se r e' un crank di P_n).
import sys
from collections import Counter
sys.path.insert(0, '.')
from l35_orbite import Wd, comps, ordered, rstats

if __name__ == '__main__':
    names = ['K', 'crank', 'rank', 'kappa']
    for n in [int(x) for x in sys.argv[1:]] or (9, 14, 19, 24):
        seen = set()
        bad = Counter()
        tot = Counter()
        for w in comps(n):
            if not ordered(w):
                continue
            orb = [Wd.act(w, i) for i in range(5)]
            key = min(orb)
            if key in seen:
                continue
            seen.add(key)
            Y = [x for x in orb if ordered(x)]
            tot[len(Y)] += 1
            if len(Y) < 2:
                continue
            R = [rstats(y) for y in Y]
            for ri in range(4):
                vals = [r[ri] for r in R]
                if len(set(vals)) < len(vals):
                    bad[(names[ri], len(Y))] += 1
        print('n', n, 'orbite per |S|', dict(tot), 'non separate', dict(bad), flush=True)
