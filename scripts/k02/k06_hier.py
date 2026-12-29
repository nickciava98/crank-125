# Family GKS-lin, hierarchical and exact: s = a.c + b.m (mod 125), a in (Z/125)^5/<1>, b in (Z/125)^5.
# Level 5: all (a, multiset b) exactly. Level 25 and 125: lifts of the survivors of the previous level only,
# screened with float64 BLAS modulo one prime P = 1 mod 125 (zero mod P is necessary for an exact zero),
# then every screened pair confirmed exactly in Z[omega_M].
import os, sys, numpy as np, itertools, time
from collections import defaultdict
from k04_gks import Exact, is_zero
from k05_level import small_primes, tables
def msets(M): return [tuple(x) for x in itertools.combinations_with_replacement(range(M), 5)]
def level(ex, M, groups, P, block=2000):
    """groups: dict a_tuple(mod M) -> list of multisets b (mod M) to test. Returns exact zeros of V_M."""
    keysA = sorted(groups); A = np.array(keysA, dtype=np.int64)
    allB = sorted({b for bs in groups.values() for b in bs}); Bi = {b: i for i, b in enumerate(allB)}
    B = np.array(allB, dtype=np.int64).reshape(-1, 5)
    T, Pm = tables(ex, P, M, A, B)
    bycols = defaultdict(list)
    for i, a in enumerate(keysA): bycols[tuple(groups[a])].append(i)
    cand = []
    for cols, rows in bycols.items():
        ci = np.array([Bi[b] for b in cols]); Pc = Pm[ci]
        for r0 in range(0, len(rows), block):
            rr = np.array(rows[r0:r0+block])
            R = np.fmod(T[rr] @ Pc.T, P)
            ia, ib = np.nonzero(R == 0)
            cand += [(keysA[rr[i]], cols[j]) for i, j in zip(ia, ib)]
    return [(a, b) for a, b in cand if is_zero(ex.V(a, b, M), M)], len(cand)
def run(n):
    ex = Exact(n); P = small_primes(1)[0]; t = time.time()
    A5 = [(0,)+a for a in itertools.product(range(5), repeat=4)]
    S, nscr = level(ex, 5, {a: msets(5) for a in A5}, P)
    print(f"n={n} level 5: {len(S)} exact zeros ({nscr} screened)  [{time.time()-t:.0f}s]", flush=True)
    res = {5: S}
    import pickle; pickle.dump(S, open(f"cache/k06_{n}_5.pkl", "wb"))
    for M in (25, 125):
        L = M//5
        prev = defaultdict(set)
        for a, b in res[L]: prev[a].add(b)
        groups = {}; lifts_b = {}
        for a, bs in prev.items():
            for b in bs:
                if b not in lifts_b:
                    lifts_b[b] = sorted({tuple(sorted((x + L*d) % M for x, d in zip(b, db))) for db in itertools.product(range(5), repeat=5)})
            bl = sorted({x for b in bs for x in lifts_b[b]})
            for da in itertools.product(range(5), repeat=4):
                a2 = (0,) + tuple((x + L*d) % M for x, d in zip(a[1:], da))
                groups[a2] = bl
        tot = sum(len(v) for v in groups.values())
        S, nscr = level(ex, M, groups, P)
        res[M] = S
        import pickle; pickle.dump(S, open(f"cache/k06_{n}_{M}.pkl", "wb"))
        if M == int(os.environ.get("K06_STOP", 0)): break
        print(f"n={n} level {M}: {len(groups)} a's, {tot} pairs tested; {nscr} screened, {len(S)} exact zeros  [{time.time()-t:.0f}s]", flush=True)
        if not S: break
    return res
if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        res = run(n)
        top = max(res)
        print(f"n={n}: equidistributed mod {top}: {len(res[top])}")
        for a, b in res[top][:10]: print("   a =", a, "b =", b)
