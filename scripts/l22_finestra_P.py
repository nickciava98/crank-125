# Punto 4, famiglia W: s(w) = L(fin) + f . I(pre, post) mod 5, con w = pre . fin . post la scomposizione della
# finestra alpha (Teorema 2) su W_{5k+4}, L una biiezione dei 5 riempimenti in Z/5 e I invarianti di pre e post.
# Su ogni orbita di alpha pre e post sono fermi: s e' equidistribuita su W_n per ogni L biiettiva e ogni f. Quindi
# s e' equidistribuita su E_n se e solo se lo e' sulle ordinate Phi(P_n): si fa la FFT su P_n.
# Coordinate: c(fin) per 112, 121, 211, 22 (c(1111) = 0, la traslazione e' assorbita), poi f sugli invarianti.
# Uso: l22_finestra_P.py n1 n2 ...
import sys

import numpy as np

sys.path.insert(0, '../ramo-C')
sys.path.insert(0, '../ramo-B')
from c2_finestra import Window  # noqa: E402
from fam import blocks, iota, parts  # noqa: E402

Z = np.exp(2j * np.pi / 5)
Wd = Window(5, 5)
FIN = ['112', '121', '211', '22']
KEYS = ['j', 'nB', 'nC', 'a_post', 't_post', 'crank_post']


def ag_crank(lam):
    w = lam.count(1)
    if w == 0:
        return max(lam) if lam else 0
    return sum(1 for x in lam if x > w) - w


def inv(w):
    pre, fin, post = Wd.split(w)
    j = len(pre) and sum(map(int, pre)) // 5
    blk = [pre[i:i + 3] for i in range(0, 0)]
    # pre = j blocchi «f 2» con f in {111, 12, 21}: si leggono da sinistra
    nB = nC = 0
    s = pre
    while s:
        if s.startswith('1112'):
            s = s[4:]
        elif s.startswith('122'):
            nB += 1; s = s[3:]
        elif s.startswith('212'):
            nC += 1; s = s[3:]
        else:
            raise ValueError(pre)
    a, b = blocks(post)
    lam = [1] * a + [x + 2 for x in b]
    return fin, {'j': j, 'nB': nB, 'nC': nC, 'a_post': a, 't_post': len(b), 'crank_post': ag_crank(lam)}


def run(ns, keys=KEYS):
    k = len(keys)
    alive = None
    for n in ns:
        H = np.zeros((5,) * (4 + k), dtype=complex)
        for lam in parts(n):
            fin, I = inv(iota(lam))
            idx = tuple(int(fin == x) for x in FIN) + tuple(I[x] % 5 for x in keys)
            H[idx] += 1
        S = np.fft.ifftn(H) * H.size
        ok = np.abs(S) < 1e-6
        alive = ok if alive is None else alive & ok
        print('n =', n, 'f con somma nulla su P_n:', int(ok.sum()), 'vive:', int(alive.sum()), flush=True)
    # tieni solo le L biiettive: c(1111) = 0 e c(112..22) distinti e non nulli
    out = []
    for f in np.argwhere(alive):
        c = [0] + f[:4].tolist()
        if len(set(c)) == 5:
            out.append(f.tolist())
    print('biiettive vive:', len(out))
    return out


if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1:]] or [9, 14, 19, 24, 29]
    for f in run(ns)[:20]:
        print(f)
