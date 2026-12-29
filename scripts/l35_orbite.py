# Punto 4, famiglia O (orbite della finestra che toccano le ordinate): per w in E_n
#   s(w) = etichetta della finestra, se nessuna delle 5 parole alpha^i(w) e' ordinata;
#   s(w) = r(w) + c . fin(w) altrimenti, con r in {K (l33), crank, rank, kappa di Psi(w)}, c in Z/5.
# Sulle orbite senza ordinate fin ha classi uguali; resta la condizione sum_{O \ Phi(P)} zeta^{r + c fin} = 0, con O
# l'unione delle orbite che toccano Phi(P). Stampa le classi su O \ Phi(P), n = 9..29.
import os
import sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'ramo-C'))
from c2_finestra import Window
from l26_feat import comps, pstats
from l33_krev import K, ordered, split

Wd = Window(5, 5)


def rstats(w):
    a, b = split(w)
    lam = tuple(sorted([1] * a + [x + 2 for x in b], reverse=True))
    c, r, k = pstats(lam)
    return [K(w), c % 5, r % 5, k % 5]


if __name__ == '__main__':
    for n in (9, 14, 19, 24, 29):
        X = []
        nU = 0
        for w in comps(n):
            if ordered(w):
                continue
            orb = [Wd.act(w, i) for i in range(5)]
            if any(ordered(x) for x in orb):
                X.append(rstats(w) + [Wd.idx[Wd.split(w)[1]]])
            else:
                nU += 1
        X = np.array(X)
        ok = []
        for ri, name in enumerate(['K', 'crank', 'rank', 'kappa']):
            for c in range(5):
                v = (X[:, ri] + c * X[:, 4]) % 5
                cnt = np.bincount(v, minlength=5)
                if cnt.min() == cnt.max():
                    ok.append((name, c))
        print('n =', n, '|U| =', nU, '|O \\ Phi(P)| =', len(X), 'buone:', ok, flush=True)
