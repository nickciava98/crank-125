"""k65 (giro 62, riga 10): ricerca cieca in 𝓛_P sul fondo di B.  B_fixed(M) = {(k, R)}: k 5-nucleo, R partizione,
|k| + |R| = M (n = 25M + 24; la parte di B con Q costante, dopo le orbite libere della rotazione di Q).
Menu di azioni di ℤ/5 su R: h1 ruota il primo 5-quoziente iterato non costante, h2 ruota il 5-quoziente di livello 1
(se non costante).  Programmi: sequenze di ≤ 2 azioni distinte, poi una forma affine (ℤ/5) nelle cariche c1..c4 di k
e d1..d4 del 5-nucleo di R, scelta per classe di M modulo 5 (CASE sulla classe del bersaglio, come nel Teorema B).
Criterio: la forma è equidistribuita sul residuo per ogni M della classe (M ≡ 2: 2, 7, 12, 17; ecc.), conteggio esatto.
Uso: python3 bsearch.py"""
import sys, itertools
import numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
import ctk
from peel import rot_iter, rot_lev1

CLASSES = {2: [2, 7, 12, 17], 3: [3, 8, 13, 18], 4: [4, 9, 14, 19]}
MMAX = 19
cores = ctk.cores_upto(5, MMAX)
C8 = np.array(list(itertools.product(range(5), repeat=8)))

def act(R, i):
    if not R:
        return R
    x = rot_iter(R) if i == 1 else rot_lev1(R)
    return R if x is None else x

def residue(Rs, seq):
    """partizioni R (di una taglia) fuori dai pezzi liberi, con la semantica di peel.pieces."""
    idx = {R: j for j, R in enumerate(Rs)}
    out = np.zeros(len(Rs), bool)
    for i in seq:
        nxt = np.array([idx[act(R, i)] for R in Rs])
        O = [np.arange(len(Rs))]
        for _ in range(4):
            O.append(nxt[O[-1]])
        assert (nxt[O[-1]] == O[0]).all()
        O = np.stack(O)
        free = np.ones(len(Rs), bool)
        for a in range(5):
            for b in range(a + 1, 5):
                free &= O[a] != O[b]
        out |= free & ~out[O].any(0)
    return [R for R, o in zip(Rs, out) if not o]

def table(M, seq):
    """istogramma intero sulle 5^8 classi di (c1..c4, d1..d4) mod 5 del residuo."""
    h = np.zeros(5 ** 8, dtype=np.int64)
    for s, c in cores:
        if s > M:
            continue
        Rs = [tuple(p) for p in ctk.parts(M - s)]
        for R in residue(Rs, seq):
            d = ctk.abacus(list(R), 5)[0] if R else [0] * 5
            v = [x % 5 for x in list(c[1:]) + list(d[1:])]
            h[int(np.dot(v, 5 ** np.arange(7, -1, -1)))] += 1
    return h

if __name__ == '__main__':
    seqs = [(), (1,), (2,), (1, 2), (2, 1)]
    for seq in seqs:
        for cl, Ms in CLASSES.items():
            alive = None
            sizes = []
            for M in sorted(Ms, reverse=True):
                h = table(M, seq)
                sizes.append(int(h.sum()))
                ok = []
                if alive is None:
                    S = np.fft.fftn(h.reshape((5,) * 8)).reshape(-1)
                    cand = [int(j) for j in np.where(np.abs(S) < 1e-7 * max(1, h.sum()))[0] if j]
                else:
                    cand = alive
                for j in cand:
                    vals = (C8 @ C8[j]) % 5
                    cnt = np.bincount(vals, weights=h, minlength=5)
                    if len(set(cnt.astype(np.int64).tolist())) == 1:
                        ok.append(j)
                alive = ok
            print(f"seq={seq} M≡{cl} (M = {Ms}): residuo {sizes}, forme equidistribuite a ogni M: {len(alive)}"
                  + (f", es. {[C8[j].tolist() for j in alive[:4]]}" if alive else ""), flush=True)
