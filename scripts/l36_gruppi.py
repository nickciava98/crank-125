# Punto 4, famiglia O con spostamento per orbita: sulle orbite della finestra che toccano le ordinate, s(x) =
# fin(x) + g(o) con g(o) = r(y_o) - fin(y_o), y_o l'ordinata canonica dell'orbita (etichetta minima o massima) e
# r in {K, crank, rank, kappa di Psi}. Allora sum_X zeta^s = -sum_o zeta^{g(o)} sum_{y in o ordinata} zeta^{fin(y)},
# cioe' serve che r'(y) = fin(y) + g(o) abbia classi uguali sulle partizioni. Stampa le classi di r', n = 9..29.
import sys
import numpy as np
sys.path.insert(0, '.')
from l35_orbite import Wd, comps, ordered, rstats

if __name__ == '__main__':
    for n in (9, 14, 19, 24, 29):
        seen = set()
        cnt = {(ri, can): np.zeros(5, dtype=int) for ri in range(4) for can in ('min', 'max')}
        for w in comps(n):
            if not ordered(w):
                continue
            orb = [Wd.act(w, i) for i in range(5)]
            key = min(orb)
            if key in seen:
                continue
            seen.add(key)
            Y = sorted((Wd.idx[Wd.split(x)[1]], x) for x in orb if ordered(x))
            for can, y in (('min', Y[0]), ('max', Y[-1])):
                rs = rstats(y[1])
                for ri in range(4):
                    g = rs[ri] - y[0]
                    for f, _ in Y:
                        cnt[(ri, can)][(f + g) % 5] += 1
        print('n =', n, {('%s/%s' % (['K', 'crank', 'rank', 'kappa'][ri], can)): list(v) for (ri, can), v in cnt.items()},
              flush=True)
