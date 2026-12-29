# Punto 4: vettore di statistiche mod 5 per ogni parola di E_n (le non ordinate), calcolato in parallelo.
# Salva scripts/dati/feat_<n>.npy (uint8, una riga per parola di E_n) e l'elenco delle colonne.
# Statistiche: finestra (one-hot di 112, 121, 211, 22), maj (prime celle dei domino), majL (ultime celle), invT e
# majT, desT (inversioni, indice maggiore, discese della successione delle code), invW (coppie 2 prima di 1), n2, a, t,
# ultima e prima coda, crank, rank e kappa GKS di Psi(w), crank, rank, parte massima e numero di parti della
# partizione di bordo B(w) (per ogni 2, il numero di 1 alla sua destra).
# Uso: l26_feat.py n [processi]
import os
import sys
from functools import lru_cache
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'ramo-C'))
sys.path.insert(0, os.path.join(HERE, '..', 'ramo-B'))
from c1_gks import GKS  # noqa: E402
from c2_finestra import Window  # noqa: E402

COLS = ['f112', 'f121', 'f211', 'f22', 'maj', 'majL', 'invT', 'majT', 'desT', 'invW', 'n2', 'a', 't', 'last',
        'first', 'crankP', 'rankP', 'kGKS', 'crankB', 'rankB', 'LB', 'lenB']
Wd = Window(5, 5)
G5 = GKS(5, 4)


def ag_crank(lam):
    w = lam.count(1)
    if w == 0:
        return max(lam) if lam else 0
    return sum(1 for x in lam if x > w) - w


@lru_cache(None)
def pstats(lam):
    return ag_crank(lam), (max(lam) - len(lam)) if lam else 0, G5.kappa(lam)


def comps(n):
    if n == 0:
        yield ''
        return
    for c in comps(n - 1):
        yield '1' + c
    if n >= 2:
        for c in comps(n - 2):
            yield '2' + c


def feat(w):
    i = w.find('2')
    a = len(w) if i < 0 else i
    b = [] if i < 0 else [len(x) for x in w[i + 1:].split('2')]
    if all(b[k] <= b[k + 1] for k in range(len(b) - 1)):
        return None
    tails = [x + 2 for x in b]
    t = len(tails)
    fin = Wd.split(w)[1]
    p = maj = n2 = 0
    for ch in w:
        if ch == '2':
            maj += p + 1; n2 += 1
        p += int(ch)
    invT = sum(1 for x in range(t) for y in range(x + 1, t) if tails[x] > tails[y])
    desc = [k + 1 for k in range(t - 1) if tails[k] > tails[k + 1]]
    ones_right = []
    c1 = 0
    for ch in reversed(w):
        if ch == '1':
            c1 += 1
        else:
            ones_right.append(c1)
    B = tuple(sorted((x for x in ones_right if x > 0), reverse=True))
    c2 = 0; invW = 0
    for ch in w:
        if ch == '2':
            c2 += 1
        else:
            invW += c2
    lam = tuple(sorted([1] * a + tails, reverse=True))
    cP, rP, kP = pstats(lam)
    v = [int(fin == '112'), int(fin == '121'), int(fin == '211'), int(fin == '22'), maj, maj + n2, invT, sum(desc),
         len(desc), invW, n2, a, t, tails[-1], tails[0], cP, rP, kP, ag_crank(B) if B else 0,
         (B[0] - len(B)) if B else 0, B[0] if B else 0, len(B)]
    return [x % 5 for x in v]


def work(args):
    n, pre = args
    out = []
    for rest in comps(n - sum(map(int, pre))):
        f = feat(pre + rest)
        if f is not None:
            out.append(f)
    return np.array(out, dtype=np.uint8).reshape(-1, len(COLS))


def prefixes(n, d):
    # prefissi di peso d (o d - 1 seguito da 2) che ripartiscono W_n
    res = []
    for p in comps(d):
        res.append(p)
    for p in comps(d - 1):
        res.append(p + '2')
    return [p for p in res if sum(map(int, p)) <= n]


if __name__ == '__main__':
    n = int(sys.argv[1]); procs = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    d = min(10, n - 2)
    jobs = [(n, p) for p in prefixes(n, d)]
    with Pool(procs) as pool:
        parts_ = pool.map(work, jobs, chunksize=1)
    M = np.concatenate(parts_)
    os.makedirs(os.path.join(HERE, 'dati'), exist_ok=True)
    np.save(os.path.join(HERE, 'dati', 'feat_%d.npy' % n), M)
    print('n =', n, '|E_n| =', len(M), 'colonne', len(COLS))
