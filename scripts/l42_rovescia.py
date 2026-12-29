# Punto 4: Lemma X con la finestra letta da destra (alpha' = rev . alpha . rev). Le orbite che toccano le ordinate sono
# in gran parte singole (una sola ordinata). Prova di covarianza come l36: r'(y) = fin'(y) + r(y_o) - fin'(y_o), con
# y_o l'ordinata canonica dell'orbita (etichetta minima o massima), r in {K, crank, rank, kappa}; classi su P_n.
import sys
import numpy as np
sys.path.insert(0, '.')
from l35_orbite import Wd, comps, ordered, rstats


def act(w, i):
    return Wd.act(w[::-1], i)[::-1]


def lab(w):
    return Wd.idx[Wd.split(w[::-1])[1]]


if __name__ == '__main__':
    for n in (9, 14, 19, 24, 29):
        seen = set()
        cnt = {(ri, can): np.zeros(5, dtype=int) for ri in range(4) for can in ('min', 'max')}
        for w in comps(n):
            if not ordered(w):
                continue
            orb = [act(w, i) for i in range(5)]
            key = min(orb)
            if key in seen:
                continue
            seen.add(key)
            Y = sorted((lab(x), x) for x in orb if ordered(x))
            for can, y in (('min', Y[0]), ('max', Y[-1])):
                rs = rstats(y[1])
                for ri in range(4):
                    g = rs[ri] - y[0]
                    for f, _ in Y:
                        cnt[(ri, can)][(f + g) % 5] += 1
        good = [k for k, v in cnt.items() if v.min() == v.max()]
        print('n =', n, 'classi uguali per:', good, {('%s/%s' % (['K', 'crank', 'rank', 'kappa'][ri], c)): v.tolist()
                                                     for (ri, c), v in cnt.items() if c == 'min'}, flush=True)
