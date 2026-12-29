# Punto 4: immersioni equivarianti g: P_n -> W_n della forma pre . fin . post (Teorema 2) con codifiche diverse di
# mu (nel pre) e di lambda_Q (nel post). Si misurano |g(P) ∩ Phi(P)| e la lunghezza delle catene di Garsia-Milne
# E -> E' = W \ g(P). Se g(P) ∩ Phi(P) e' vuoto, la catena ha lunghezza <= 1 e il crank su E ha la forma chiusa
#   s(x) = fin(x) se x non e' in g(P),  s(x) = fin(Phi(g^{-1}(x))) se x = g(lambda).
# Codifiche: 'ord' = Phi (code crescenti), 'rev' = code decrescenti.
# Uso: l25_catene.py n1 n2 ...
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(os.path.join(HERE, '..', 'ramo-A'))
exec(open('a7_iota.py').read().split("if __name__")[0])
os.chdir(HERE)


def phi_rev(l):
    return '1' * l.count(1) + ''.join('2' + '1' * (j - 2) for j in sorted((x for x in l if x >= 2), reverse=True))


ENC = {'ord': iota, 'rev': phi_rev}


def make_g(epre, epost):
    def g(l):
        c, q = core_q(l)
        core = unabacus(c, [()] * 5); k = kappa(l)
        t = core
        while kappa(t) != 4:
            t = beta(t)
        mu = unabacus(gamma_vec(abacus(t)[0]), [()] * 5)
        cells = ''.join('A' if ch == '1' else 'BC' for ch in ENC[epre](mu))
        pre = ''.join(FILL[x] + '2' for x in cells)
        post = ENC[epost](unabacus([0] * 5, q))
        return pre + W4[k] + post
    return g


def ordered_w(w):
    a, b = blocks(w)
    return all(b[x] <= b[x + 1] for x in range(len(b) - 1))


if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1:]] or [9, 14, 19, 24]
    for epre in ('ord', 'rev'):
        for epost in ('ord', 'rev'):
            g = make_g(epre, epost)
            for n in ns:
                P = list(parts(n))
                G = {g(l): l for l in P}
                assert len(G) == len(P)
                over = sum(1 for w in G if ordered_w(w))
                # catene: x in E; finche' z in g(P): z = Phi(g^{-1} z)
                L = Counter()
                for l in P:
                    x = iota(l)
                for w, l in G.items():
                    if ordered_w(w):
                        continue
                    z = w; s = 0
                    while z in G:
                        z = iota(G[z]); s += 1
                    L[s] += 1
                print('pre', epre, 'post', epost, 'n', n, 'p(n)', len(P), '|g(P) ∩ Phi(P)|', over,
                      'catene (lunghezza: numero) sulle x in E ∩ g(P):', dict(sorted(L.items())), flush=True)
