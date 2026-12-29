# Punto 4, famiglia A_k (statistiche a stati finiti): un automa deterministico con k stati legge la parola (da sinistra
# o da destra), stato iniziale 0, transizioni delta(stato, lettera); s(w) = somma dei pesi delle transizioni usate
# (+ peso dello stato finale, + c . r(Psi(w)) con r in {crank, rank, kappa GKS} se richiesto) mod 5.
# Per ogni struttura di transizioni una FFT su (Z/5)^D prova TUTTI i pesi; le vive su E_14 passano a E_19, E_24, E_29.
# Uso: l32_automi.py k extra processi    (extra = 0 niente, 1 stato finale, 2 stato finale + r(Psi),
#      3 stato finale + K(w) di l33, il crank GKS letto sulla parola)
import itertools
import os
import sys
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from l26_feat import comps, pstats  # noqa: E402
from l33_krev import K  # noqa: E402

NS = [14, 19, 24, 29]
DATA = {}


def ordered(w):
    i = w.find('2')
    if i < 0:
        return True
    b = [len(x) for x in w[i + 1:].split('2')]
    return all(b[k] <= b[k + 1] for k in range(len(b) - 1))


def load(n):
    E = [w for w in comps(n) if not ordered(w)]
    L = np.full((len(E), n), -1, dtype=np.int8)
    for r, w in enumerate(E):
        L[r, :len(w)] = [int(c) - 1 for c in w]
    R = np.full_like(L, -1)
    for r, w in enumerate(E):
        R[r, :len(w)] = [int(c) - 1 for c in reversed(w)]
    P = np.zeros((len(E), 4), dtype=np.int64)
    for r, w in enumerate(E):
        i = w.find('2')
        a = len(w) if i < 0 else i
        tails = [len(x) + 2 for x in w[i + 1:].split('2')]
        P[r] = [x % 5 for x in pstats(tuple(sorted([1] * a + tails, reverse=True)))] + [K(w)]
    return L, R, P


def counts(k, delta, words):
    N = words.shape[0]
    st = np.zeros(N, dtype=np.int64)
    C = np.zeros((N, 2 * k), dtype=np.int64)
    rows = np.arange(N)
    for j in range(words.shape[1]):
        c = words[:, j]
        live = c >= 0
        idx = 2 * st + np.where(live, c, 0)
        np.add.at(C, (rows[live], idx[live]), 1)
        st = np.where(live, delta[idx], st)
    return C, st


def zeros_for(k, extra, delta, n, direction):
    L, R, P = DATA[n]
    C, st = counts(k, delta, L if direction == 0 else R)
    cols = [C % 5]
    if extra >= 1:
        cols.append(np.eye(k, dtype=np.int64)[st])
    X = np.concatenate(cols, axis=1)
    res = []
    rlist = [None] if extra < 2 else ([0, 1, 2] if extra == 2 else [3])
    for r in rlist:
        Y = X if r is None else np.concatenate([X, P[:, r:r + 1]], axis=1)
        D = Y.shape[1]
        idx = np.ravel_multi_index(Y.T, (5,) * D)
        H = np.bincount(idx, minlength=5 ** D).reshape((5,) * D).astype(complex)
        S = np.fft.fftn(H)
        ok = np.abs(S) < 1e-6
        ok.flat[0] = False
        res.append(ok)
    return res


def init():
    for n in NS[:3]:
        DATA[n] = load(n)


def test(job):
    k, extra, direction, delta = job
    delta = np.array(delta, dtype=np.int64)
    alive = None
    for n in NS[:3]:
        z = zeros_for(k, extra, delta, n, direction)
        alive = z if alive is None else [a & b for a, b in zip(alive, z)]
        if not any(a.any() for a in alive):
            return job, n, 0, []
    tot = sum(int(a.sum()) for a in alive)
    return job, None, tot, [(i, f.tolist()) for i, a in enumerate(alive) for f in np.argwhere(a)[:3]]


if __name__ == '__main__':
    k = int(sys.argv[1]); extra = int(sys.argv[2]); procs = int(sys.argv[3])
    jobs = [(k, extra, d, list(delta)) for d in (0, 1) for delta in itertools.product(range(k), repeat=2 * k)]
    dead = {}
    surv = 0
    with Pool(procs, initializer=init) as pool:
        for job, n, tot, ex in pool.imap_unordered(test, jobs, chunksize=16):
            if n is None:
                surv += 1
                print('VIVA fino a n = 24', job, tot, ex[:3], flush=True)
            else:
                dead[n] = dead.get(n, 0) + 1
    print('k =', k, 'extra =', extra, 'strutture', len(jobs), 'morte per n:', dead, 'vive a 24:', surv, flush=True)
