# Stage 1: exact set of a in F_5^k with a.X equidistributed mod 5 on P_n (exact DFT in Z[zeta_5]).
import sys, numpy as np, itertools, json
from kdrv import hist
NAMES = ["rank","crank","l","lam1","durfee","omega","distinct","BG","odd","nlam","c0","c1","c2","c3","c4","Q0","Q1","Q2","Q3","Q4","sumsq"]
def survivors5(H):
    k = H.ndim
    A = H.astype(np.int64)[..., None] * np.array([1,0,0,0,0], dtype=np.int64)  # Z[zeta] as coeff vectors
    for ax in range(k):
        parts = []
        for u in range(5):
            acc = np.zeros_like(np.take(A, 0, axis=ax))
            for x in range(5):
                acc = acc + np.roll(np.take(A, x, axis=ax), (u*x) % 5, axis=-1)
            parts.append(acc)
        A = np.stack(parts, axis=ax)
    zero = (A == A[..., :1]).all(axis=-1)   # sum c_r zeta^r = 0 iff all c_r equal
    return zero
def run(n, stats):
    H = hist(n, [(s, 5) for s in stats])
    Z = survivors5(H)
    sv = [a for a in itertools.product(range(5), repeat=len(stats)) if any(a) and Z[a]]
    # normalise up to units: first nonzero coord = 1
    norm = sorted({a for a in sv if a[next(i for i, x in enumerate(a) if x)] == 1})
    return H, norm
if __name__ == "__main__":
    n = int(sys.argv[1]); stats = [int(x) for x in sys.argv[2].split(",")]
    H, norm = run(n, stats)
    print(f"n={n} stats={[NAMES[s] for s in stats]}  survivors mod 5 (up to units): {len(norm)}")
    for a in norm[:60]:
        print("  ", " + ".join(f"{c}*{NAMES[s]}" for c, s in zip(a, stats) if c))
