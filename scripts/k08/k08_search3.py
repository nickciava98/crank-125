# Row 4 search with exact DFT in Z[omega_M] (needed for s >= 3, where projection matrices are too large).
# Statistic a.N + f[end] mod 125; level 5 exhaustive, levels 25/125 on lifts of survivors.
import os, sys, itertools, numpy as np, time
from k08_feat import feat_law_fast, feat_law_rev
feat_law = feat_law_rev if os.environ.get("K08_REV") else feat_law_fast
def G_of(law_qc, M, step, k):
    """law_qc: (M, 5,..,5) counts with comb value c. Returns G[b] = sum_{c,x} law ω^c ω^{step b.x},
    as int array (5,..,5, M) of coefficient vectors."""
    A = np.moveaxis(law_qc, 0, -1).astype(np.int64)          # (5^k..., M): coefficient of ω^c
    for ax in range(k):
        parts = []
        for u in range(5):
            acc = 0
            for x in range(5):
                acc = acc + np.roll(np.take(A, x, axis=ax), (step*u*x) % M, axis=-1)
            parts.append(acc)
        A = np.stack(parts, axis=ax)
    return A
def zero(c, M):
    c = c.reshape(c.shape[:-1] + (5, M//5))
    return (c == c[..., :1, :]).all(axis=(-2, -1))
def solve(n, s, delta, a, f, M):
    """lifts (a + step b, f + step g) equidistributed mod M, given (a, f) equidistributed mod M/5 (or M = 5, a = f = 0)."""
    k = 2*s; step = M//5
    law = feat_law(n, s, delta, 5, L=list(a), Mc=M)            # (s, M, 5^k)
    G = [G_of(law[q], M, step, k) for q in range(s)]
    out = []
    for g in itertools.product(range(5), repeat=s):
        tot = 0
        for q in range(s): tot = tot + np.roll(G[q], (f[q] + step*g[q]) % M, axis=-1)
        Z = zero(tot, M)
        for b in zip(*np.nonzero(Z)):
            out.append((tuple((x + step*y) % 125 for x, y in zip(a, b)), tuple((x + step*y) % 125 for x, y in zip(f, g))))
    return out
def run_delta(n, s, delta):
    k = 2*s
    s5 = solve(n, s, delta, [0]*k, [0]*s, 5)
    s5 = [(a, f) for a, f in s5 if any(a) or any(f)]
    s25 = [x for a, f in s5 for x in solve(n, s, delta, a, f, 25)]
    s125 = [x for a, f in s25 for x in solve(n, s, delta, a, f, 125)]
    return s5, s25, s125
def reachable(s, dl):
    seen = {0}; todo = [0]
    while todo:
        q = todo.pop()
        for x in (0, 1):
            r = dl[2*q + x]
            if r not in seen: seen.add(r); todo.append(r)
    return len(seen) == s
def canonical(s):
    """delta tables with every state reachable from 0, one per class under relabelling of states 1..s-1.
    (Unreachable states: the statistic is that of a smaller automaton; relabelling: same statistics.)"""
    out = set()
    for dl in itertools.product(range(s), repeat=2*s):
        if not reachable(s, dl): continue
        best = None
        for perm in itertools.permutations(range(1, s)):
            pi = (0,) + perm                          # old state i -> new state pi[i]
            new = [0]*(2*s)
            for q in range(s):
                for x in (0, 1): new[2*pi[q] + x] = pi[dl[2*q + x]]
            t = tuple(new); best = t if best is None or t < best else best
        out.add(best)
    return sorted(out)
if __name__ == "__main__":
    n = int(sys.argv[1]); s = int(sys.argv[2]); part = int(sys.argv[3]); parts = int(sys.argv[4])
    t0 = time.time()
    deltas = canonical(s)[part::parts]
    tot = [0, 0, 0]
    for dl in deltas:
        delta = [[dl[2*q], dl[2*q+1]] for q in range(s)]
        r = run_delta(n, s, delta)
        tot = [x + len(y) for x, y in zip(tot, r)]
        print(f"s={s} delta={delta}: mod5 {len(r[0])}, mod25 {len(r[1])}, mod125 {len(r[2])}  [{time.time()-t0:.0f}s]", flush=True)
        for a, f in r[2][:5]: print("    CRANK?", a, f)
    print("totals", tot)
