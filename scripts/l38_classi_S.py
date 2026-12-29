# Punto 4, Lemma X: per un'orbita della finestra che tocca le ordinate, l'insieme S delle etichette ordinate dipende
# solo da (J = 1 o no, e, c, d): e = coda del blocco prima del 2 finale del pre (-inf se non c'e'), c = 1 iniziali del
# post, d = b_1 - c con b_1 la prima coda del post (+inf se non c'e'). Formula (dimostrata nelle note):
#   J = 1:  S = {0} se d < 0, {0,1,4} se d = 0, {0,1,2,4} se d = 1, tutto se d >= 2;
#   J >= 2: 0 in S sse e <= 4 + c e d >= 4; 1 sse e <= 2, c >= 2, d >= 0; 2 sse e <= 1, d >= 1;
#           3 sse e <= 0, d >= 2; 4 sse e <= 0, d >= 0;
# piu' la condizione che il pre e il post (senza i loro 1 iniziali) abbiano code non decrescenti.
# Controllo: formula = conteggio diretto su ogni orbita, n = 9..29; stampa anche i conteggi per tipo.
import sys
from collections import Counter
sys.path.insert(0, '.')
from l35_orbite import Wd, comps, ordered
from l33_krev import split

INF = 10 ** 9


def predicted(pre, post):
    if post:
        i = post.find('2')
        c = len(post) if i < 0 else i
        rest = '' if i < 0 else post[i + 1:]
        b1 = INF if i < 0 else len(rest.split('2')[0])
    else:
        c, b1 = 0, INF
    d = b1 - c if b1 < INF else INF
    if pre == '':
        if d < 0:
            return (0,)
        return {0: (0, 1, 4), 1: (0, 1, 2, 4)}.get(d, (0, 1, 2, 3, 4))
    a, b = split(pre)
    e = -INF if len(b) == 1 else b[-2]
    S = []
    if e <= 4 + c and d >= 4: S.append(0)
    if e <= 2 and c >= 2 and d >= 0: S.append(1)
    if e <= 1 and d >= 1: S.append(2)
    if e <= 0 and d >= 2: S.append(3)
    if e <= 0 and d >= 0: S.append(4)
    return tuple(S)


if __name__ == '__main__':
    for n in (9, 14, 19, 24, 29):
        seen = set(); bad = 0; C = Counter(); X = 0
        for w in comps(n):
            if not ordered(w):
                continue
            orb = [Wd.act(w, i) for i in range(5)]
            key = min(orb)
            if key in seen:
                continue
            seen.add(key)
            S = tuple(sorted(Wd.idx[Wd.split(x)[1]] for x in orb if ordered(x)))
            pre, _, post = Wd.split(w)
            if predicted(pre, post) != S:
                bad += 1
            C[('J1' if pre == '' else 'J2+', S)] += 1
            X += 5 - len(S)
        print('n =', n, 'orbite', len(seen), 'formula sbagliata:', bad, '|X| =', X, flush=True)
