# Giro 7: validita' delle celle del crank per celle (l56) a partire dalle sole ordinate: per ogni lambda |- n la cella
# di Phi(lambda) (con le fusioni eccezionali); ogni valore del rank deve comparire al piu' m = |cella|/5 volte fra le
# ordinate della cella. Controlla anche l'equidistribuzione del rank su P_n. Uso: l57_valida.py processi n...
import sys
from collections import Counter
from multiprocessing import Pool
sys.path.insert(0, '.')
from l56_crank_celle import cell, exc_pairs, rank, ordered, lam_of
from clib import parts, iota


def run(n):
    k = (n - 4) // 5
    EXC = exc_pairs(k)
    seen = set()
    bad = 0
    ncell = 0
    rk = [0] * 5
    for lam in parts(n):
        rk[rank(lam) % 5] += 1
        w = iota(lam)
        key, mem = cell(w, n, EXC)
        if key in seen:
            continue
        seen.add(key)
        ncell += 1
        m = len(mem) // 5
        c = Counter(rank(lam_of(x)) % 5 for _, x in mem if ordered(x))
        if max(c.values()) > m:
            bad += 1
    return n, ncell, bad, rk


if __name__ == '__main__':
    with Pool(int(sys.argv[1])) as P:
        for n, nc, bad, rk in P.imap_unordered(run, [int(x) for x in sys.argv[2:]]):
            print('n', n, 'celle con ordinate', nc, 'non valide', bad, 'rank su P_n', rk, flush=True)
