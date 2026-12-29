"""Exact decision of all level-t^2 lifts of base pairs (a0, multiset b0), reduced by the Galois symmetries.
(i) k in (Z/t^2)^*, k = 1 + t h: V(ka, kb) = sigma_k V(a, b), and k(a0 + t alpha) = a0 + t(alpha + h a0) (mod t^2): the zero
    set is invariant under alpha -> alpha + h a0, beta -> beta + h b0, so it suffices to test alpha_{i0} = 0 for one i0
    with a0_{i0} != 0 (each orbit meets this slice exactly once).
(ii) k in {1..t-1}: (a, b) -> (ka, kb) maps the lifts of (a0, b0) bijectively onto those of (k a0, k b0) (mod t):
    one representative pair per orbit.
For each representative, V = H[alpha] . P_b in F_P (float64 BLAS, exact), every multiset lift b of b0, P_b by a DFS with
prefix products; zeros in the first prime are re-tested in the second.
Usage: pair_exact2.py t n cc_surv.pkl out.pkl [nproc]   (pairs = the base pairs of cc_surv.pkl, BIG entries included)"""
import sys, os, pickle, itertools, time
import numpy as np
from collections import defaultdict
from gparams import Params
ARGS = sys.argv
t, n = int(ARGS[1]), int(ARGS[2]); SURV, OUTF = ARGS[3], ARGS[4]
NPROC = int(ARGS[5]) if len(ARGS) > 5 else 2
E = Params(t, n)
J = n // t; T2 = t * t


def canon(a0, b0):
    imgs = [(tuple(k * x % t for x in a0), tuple(sorted(k * x % t for x in b0))) for k in range(1, t)]
    return min(imgs)


alpha_of = E.alpha_of


def lift_values(b0):
    blocks = defaultdict(int)
    for x in b0: blocks[x] += 1
    return [(x, k) for x, k in sorted(blocks.items())]


def gen_P(b0, P, g, pm):
    """yield (b, P_b) for every multiset lift b of b0, with prefix products."""
    f = {}
    def F(x):
        if x not in f:
            f[x] = pm * np.array([pow(g, (x * m) % T2, P) for m in range(J + 1)], dtype=np.int64) % P
        return f[x]
    vals = []
    for x, k in lift_values(b0): vals += [x] * k
    m = len(vals)
    one = np.zeros(J + 1, dtype=np.int64); one[0] = 1
    def rec(i, lo, acc, cur):
        if i == m:
            yield tuple(sorted(cur)), acc
            return
        start = lo if i > 0 and vals[i] == vals[i - 1] else 0
        for y in range(start, t):
            x = vals[i] + t * y
            nxt = np.convolve(acc, F(x))[:J + 1] % P
            yield from rec(i + 1, y, nxt, cur + [x])
    yield from rec(0, 0, one, [])


def work(group):
    """all representatives with the same a0: the core tables H are computed once per prime."""
    a0, b0s = group
    nz = [i for i in range(t - 1) if a0[i] % t]
    rows = np.array([u for u in range(E.NB) if not nz or alpha_of(u)[nz[0]] == 0])   # a0 = 0: no slice
    P1, P2 = E.PRIMES[:2]
    g1, pm1 = E.setup(P1); H1 = E.H_of(a0, P1, g1)[rows].astype(np.float64)
    g2, pm2 = E.setup(P2); H2 = E.H_of(a0, P2, g2)
    out = []
    for b0 in b0s:
        t0 = time.time()
        cand = []; nb = 0; buf_b = []; buf_p = []
        def flush():
            PB = np.stack(buf_p, axis=1).astype(np.float64)
            R = np.fmod(H1 @ PB, P1)
            ia, ib = np.nonzero(R == 0)
            cand.extend((int(rows[i]), buf_b[j]) for i, j in zip(ia, ib))
            buf_b.clear(); buf_p.clear()
        for b, Pb in gen_P(b0, P1, g1, pm1):
            buf_b.append(b); buf_p.append(Pb); nb += 1
            if len(buf_b) == 1024: flush()
        if buf_b: flush()
        cache = {}; zeros = []
        for i, b in cand:
            if int(np.dot(H2[i].astype(object), E.P_of(b, P2, g2, pm2, cache).astype(object)) % P2) == 0:
                zeros.append((alpha_of(i), b))
        out.append((a0, b0, nb * len(rows), len(cand), zeros, time.time() - t0))
    return out


if __name__ == "__main__":
    import multiprocessing as mp
    surv = pickle.load(open(SURV, "rb"))
    base = sorted({(tuple(r[0]), tuple(r[1])) for r in surv})
    reps = sorted({canon(a, b) for a, b in base})
    done = {}
    if os.path.exists(OUTF):
        for r in pickle.load(open(OUTF, "rb")): done[(r[0], r[1])] = r
    todo = [p for p in reps if p not in done]
    print(f"base pairs {len(base)}, orbit representatives {len(reps)}, already done {len(done)}", flush=True)
    t0 = time.time()
    groups = defaultdict(list)
    for a, b in todo: groups[a].append(b)
    tasks = []
    for a, bl in groups.items():
        k = max(1, len(bl) // 6)
        tasks += [(a, bl[i:i + k]) for i in range(0, len(bl), k)]
    with mp.get_context("fork").Pool(NPROC) as pool:
        for res in pool.imap_unordered(work, tasks):
            for a0, b0, ntest, nc, zeros, dt in res:
                done[(a0, b0)] = (a0, b0, ntest, nc, zeros)
                print(f"[{len(done)}/{len(reps)}] a0={a0} b0={b0}: {ntest} lifts (slice alpha_i0 = 0), {nc} zeros mod P1, "
                      f"{len(zeros)} in both primes [{dt:.0f}s, total {time.time()-t0:.0f}s]", flush=True)
            pickle.dump(list(done.values()), open(OUTF, "wb"))
    R = list(done.values())
    print(f"representatives {len(R)}, lifts tested {sum(r[2] for r in R)}, zeros in both primes {sum(len(r[4]) for r in R)}")
