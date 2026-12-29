# Row 4 search: every automaton with s <= S states (start 0, all delta), every weight vector a in (Z/125)^{2s}
# and final weights f in (Z/125)^s.  Level 5 exhaustive by projection of the exact feature law; levels 25 and
# 125 on the lifts of the survivors (feature law with the combined coordinate L.N mod 25 or 125).
import sys, itertools, numpy as np, time
from k08_feat import feat_law_fast as feat_law
def grid(k):
    X = np.array(list(itertools.product(range(5), repeat=k)), dtype=np.int64)   # feature residues, C order
    return X
def level5(n, s, delta):
    k = 2*s; law = feat_law(n, s, delta, 5)[:, 0].reshape(s, -1)        # (s, 5^k)
    X = grid(k); A = grid(k)
    V = (A @ X.T) % 5                                                     # (5^k a, 5^k x)
    out = []
    for f in itertools.product(range(5), repeat=s):
        H = np.zeros((len(A), 5), dtype=np.int64)
        for q in range(s):
            vals = (V + f[q]) % 5
            for r in range(5): H[:, r] += (law[q][None, :] * (vals == r)).sum(axis=1)
        ok = (H == H[:, :1]).all(axis=1)
        out += [(tuple(A[i]), f) for i in np.nonzero(ok)[0]]
    return out
def lift(n, s, delta, a, f, M):
    """a, f integer lifts valid mod M/5. Returns list of (a2, f2) mod M equidistributed mod M."""
    k = 2*s; law = feat_law(n, s, delta, 5, L=list(a), Mc=M)                # (s, M, 5^k)
    law = law.reshape(s, M, -1); X = grid(k); B = grid(k); step = M//5
    V = (B @ X.T) % 5
    res = []
    for g in itertools.product(range(5), repeat=s):
        H = np.zeros((len(B), M), dtype=np.int64)
        for q in range(s):
            for c in range(M):
                row = law[q, c]
                if not row.any(): continue
                vals = (c + f[q] + step*((V + g[q]) % 5)) % M
                for r in range(M):
                    H[:, r] += (row[None, :] * (vals == r)).sum(axis=1)
        ok = (H == H[:, :1]).all(axis=1)
        for i in np.nonzero(ok)[0]:
            res.append((tuple((x + step*y) % 125 for x, y in zip(a, B[i])), tuple((x + step*y) % 125 for x, y in zip(f, g))))
    return res
if __name__ == "__main__":
    n = int(sys.argv[1]); S = int(sys.argv[2])
    t0 = time.time(); total = {5: 0, 25: 0, 125: 0}
    for s in range(1, S+1):
        for dl in itertools.product(range(s), repeat=2*s):
            delta = [[dl[2*q], dl[2*q+1]] for q in range(s)]
            sv = level5(n, s, delta)
            total[5] += len(sv)
            s25 = []
            for a, f in sv: s25 += lift(n, s, delta, a, f, 25)
            total[25] += len(s25)
            s125 = []
            for a, f in s25: s125 += lift(n, s, delta, a, f, 125)
            total[125] += len(s125)
            print(f"s={s} delta={delta}: mod5 {len(sv)}, mod25 {len(s25)}, mod125 {len(s125)}  [{time.time()-t0:.0f}s]", flush=True)
            for a, f in s125[:5]: print("    CRANK?", a, f)
    print("totals (weight vectors, not up to units):", total)
