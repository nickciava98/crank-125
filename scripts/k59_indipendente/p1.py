"""Point 1: V(a,b) = sum_j T_a(j) W_b(j), checked exactly as distributions of s over Z/t."""
import itertools
import random
import sys
import time

import numpy as np

from common import (W_dist, abacus, core_size, hooks_divisible, load_cores, multisets,
                    partition_numbers, partitions)


def run(t, n, nb, seed):
    t0 = time.time()
    p = partition_numbers(n)
    J = n // t
    parts = list(partitions(n))
    assert len(parts) == p[n]
    cs, ms = [], []
    for lam in parts:
        c, m = abacus(lam, t)
        assert sum(c) == 0
        assert core_size(c, t) + t * sum(m) == n
        if len(parts) < 5000 or random.random() < 0.05:
            assert hooks_divisible(lam, t) == sum(m)
        cs.append(c)
        ms.append(m)
    cs = np.array(cs, dtype=np.int64)
    ms = np.array(ms, dtype=np.int64)
    # cores seen in partitions vs cores from charge enumeration
    sizes, C = load_cores(t, n)
    core_index = {tuple(row): i for i, row in enumerate(C)}
    assert len(core_index) == len(C)
    seen = {tuple(row) for row in cs}
    assert seen == set(core_index), "core set from partitions != charge enumeration"
    ci = np.array([core_index[tuple(row)] for row in cs])
    K = len(C)
    # per-core multiplicity check: #partitions with core c = [y^j] P(y)^t
    Pt = [0] * (J + 1)
    Pt[0] = 1
    for _ in range(t):
        Pt = [sum(Pt[i] * p[j - i] for i in range(j + 1)) for j in range(J + 1)]
    mult = np.bincount(ci, minlength=K)
    jj = (n - sizes) // t
    assert all(mult[k] == Pt[jj[k]] for k in range(K))

    A = np.array([(0,) + a for a in itertools.product(range(t), repeat=t - 1)], dtype=np.int64)
    jmat = np.zeros((K, J + 1))
    jmat[np.arange(K), jj] = 1
    ms_all = multisets(t)
    rnd = random.Random(seed)
    bs = list(ms_all) if len(ms_all) <= nb else rnd.sample(ms_all, nb)
    bad_core = 0
    Ns, Wns = [], []
    for b in bs:
        rb = (ms @ np.array(b, dtype=np.int64)) % t
        N = np.zeros((K, t))
        np.add.at(N, (ci, rb), 1)
        Wn = np.array(W_dist(b, t, J, p), dtype=np.float64)
        if not np.array_equal(N, Wn[jj]):
            bad_core += 1
        Ns.append(N)
        Wns.append(Wn)
    bad_V = set()
    CH = 4000
    for s0 in range(0, len(A), CH):
        Ac = A[s0:s0 + CH]
        ac = (Ac @ C.T) % t
        onehot = [(ac == r).astype(np.float64) for r in range(t)]
        Tdist = np.stack([oh @ jmat for oh in onehot], axis=2)
        for bi in range(len(bs)):
            N, Wn = Ns[bi], Wns[bi]
            Venum = np.zeros((len(Ac), t))
            for r in range(t):
                Venum += np.roll(onehot[r] @ N, r, axis=1)
            Vfact = np.zeros((len(Ac), t))
            for j in range(J + 1):
                for s in range(t):
                    Vfact += np.outer(Tdist[:, j, s], np.roll(Wn[j], s))
            if not np.array_equal(Venum, Vfact):
                bad_V.add(bi)
            assert np.all(Venum.sum(axis=1) == p[n])
    bad_V = len(bad_V)
    print(f"t={t} n={n}: partitions={len(parts)} cores={K} forms a={len(A)} b tested={len(bs)} "
          f"per-core mismatches={bad_core} V mismatches={bad_V} time={time.time() - t0:.1f}s")
    return bad_core == 0 and bad_V == 0


if __name__ == "__main__":
    ok1 = run(5, 24, 10 ** 9, 1)
    ok2 = run(7, 47, int(sys.argv[1]) if len(sys.argv) > 1 else 25, 59)
    print("POINT1", "CONFERMA" if ok1 and ok2 else "DISACCORDO")
