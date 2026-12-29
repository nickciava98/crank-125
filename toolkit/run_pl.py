"""Driver of the piecewise-linear search. python3 run_pl.py t k mode n [n ...]
mode 'rw': data (r(core) mod t, w = sum i m_i mod t); 'rm': (r(core) mod t, m mod t); 'r': cores only (s = 0 piece
summed over all s: the statistic depends on the core only). Pieces: s mod t."""
import sys
import time
import numpy as np
from ctk import cores_upto, from_abacus, rvec, quot_weight_law
from search_pl import quot_res_law
from subsp import zero_subspaces


def tables(t, n, mode):
    tabs = {}
    qc = {}
    for size, c in cores_upto(t, n):
        if (n - size) % t:
            continue
        s = (n - size) // t
        kap = from_abacus(list(c), [()] * t, t)
        r = tuple(x % t for x in rvec(kap, t))
        j = 0 if mode == 'r' else s % t
        if (s, mode) not in qc:
            if mode == 'rw':
                q = np.array(quot_weight_law(t, s), dtype=np.int64)
            elif mode == 'rm':
                q = np.zeros((t,) * t, dtype=np.int64)
                for mu, v in quot_res_law(t, s).items():
                    q[mu] = v
            else:
                from ctk import tuple_counts
                q = np.int64(tuple_counts(t, s)[s])
            qc[(s, mode)] = q
        shape = (t,) * (t + (0 if mode == 'r' else 1 if mode == 'rw' else t))
        T = tabs.setdefault(j, np.zeros(shape, dtype=np.int64))
        T[r] += qc[(s, mode)]
    return tabs


if __name__ == '__main__':
    t, k, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    only = None
    args = sys.argv[4:]
    if args and args[0].startswith('piece='):
        only = int(args[0][6:])
        args = args[1:]
    for n in [int(x) for x in args]:
        for j, T in sorted(tables(t, n, mode).items()):
            if only is not None and j != only:
                continue
            t0 = time.time()
            R, free, dmax, bases = zero_subspaces(T, t, k)
            print('t=%d n=%d mode=%s piece %d |piece|=%d dimR=%d quotient dim=%d: max dim %d, %d subspaces of dim %d, exact OK %d (%.0f s)'
                  % (t, n, mode, j, T.sum(), len(R), len(free), dmax, len(bases), k, sum(ok for _, ok in bases), time.time() - t0), flush=True)
            for B, ok in bases[:6]:
                print('    ', B, ok)
