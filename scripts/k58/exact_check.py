"""Exact level-t^2 test of the CC survivors (a0, b0, alpha, beta): V(a, b) = sum_j T_a[j] P_b[j] at a primitive t^2-th
root of unity in F_P (P = 1 mod t^3, two primes).  V != 0 mod P proves V != 0 in Z[zeta_{t^2}], i.e. s = a.c + b.m is not
equidistributed mod t^2 on P_n.  For each a0 one pass over the cores gives T_{a0 + t alpha} for every alpha
(k32/g3 trick: per-bin characters, then a DFT over the bins).
Usage: exact_check.py t n cc_surv.pkl [nproc]"""
import sys, os, pickle, subprocess, itertools
import numpy as np
from collections import defaultdict
from gparams import Params
t, n = int(sys.argv[1]), int(sys.argv[2]); SURV = sys.argv[3]
NPROC = int(sys.argv[4]) if len(sys.argv) > 4 else 2
E = Params(t, n)
J, T2, T3, NB = E.J, E.T2, E.T3, E.NB
PRIMES = E.PRIMES[:2]
setup, alpha_index, H_of, P_of = E.setup, E.alpha_index, E.H_of, E.P_of


def work(item):
    a0, rows = item
    alive = rows
    for P in PRIMES:
        g, pm = setup(P); H = H_of(a0, P, g); cache = {}
        byb = defaultdict(list)
        for al, b in alive: byb[b].append(al)
        nxt = []
        for b, als in byb.items():
            Pb = P_of(b, P, g, pm, cache)
            idx = np.array([alpha_index(al) for al in als])
            V = (H[idx].astype(object).dot(Pb.astype(object))) if False else np.fmod(H[idx].astype(np.float64) @ Pb.astype(np.float64), P)
            nxt += [(al, b) for al, v in zip(als, V) if v == 0]
        alive = nxt
        if not alive: break
    return a0, len(rows), alive


if __name__ == "__main__":
    import multiprocessing as mp
    surv = pickle.load(open(SURV, "rb"))
    assert not any(r[2] == 'BIG' for r in surv), "BIG pairs present: not covered by this check"
    byA = defaultdict(set)
    for a0, b0, al, be in surv:
        b = tuple(sorted((x + t * y) % T2 for x, y in zip(b0, be)))
        byA[tuple(a0)].add((tuple(al), b))
    tot = 0; left = []
    with mp.get_context("fork").Pool(NPROC) as pool:
        for a0, k, alive in pool.imap_unordered(work, [(a, sorted(v)) for a, v in byA.items()]):
            tot += k; left += [(a0, al, b) for al, b in alive]
    print(f"distinct (a, b) tested {tot} over {len(byA)} base forms; zero in both primes {len(left)} (P = {PRIMES})")
    for r in left[:20]: print("  ", r)
    pickle.dump(left, open(SURV.replace("_surv.pkl", "_exact.pkl"), "wb"))
