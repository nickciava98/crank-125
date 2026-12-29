# Stage 2: lift mod-5 survivors to mod 25 (and mod 125 when memory allows), exact arithmetic in Z[omega].
# For a fixed integer lift L of a line a5, s = L.X + m*b.X (m = 5 or 25), b in F_5^k.
# g(x) = sum_{lambda: X mod 5 = x} omega_M^{L.X}; G(b) = sum_x g(x) zeta^{b.x}; s equidistributed mod M
# (given equidistribution mod M/5) iff G(b) = 0, and sum c_r omega^r = 0 iff c_r depends only on r mod M/5.
import sys, numpy as np, itertools
from kdrv import hist
from k02_mod5 import NAMES, run as run5
NS = 21
def zero_test(c, M):
    c = c.reshape(c.shape[:-1] + (5, M//5))   # r = (M/5)*k + r0
    return (c == c[..., :1, :]).all(axis=(-2, -1))
def lift(n, stats, L, M):
    """L: integer coefficient vector (len NS). Returns set of b in F_5^k with (L + (M/5) b).X equidistributed mod M,
    assuming L.X equidistributed mod M/5."""
    k = len(stats)
    H = hist(n, [(100, M)] + [(s, 5) for s in stats], lin=[L])   # shape (M, 5,...,5)
    A = np.moveaxis(H.astype(np.int64), 0, -1)                    # (5,..,5, M)
    step = M // 5                                                  # zeta = omega^(M/5)
    for ax in range(k):
        parts = []
        for u in range(5):
            acc = 0
            for x in range(5):
                acc = acc + np.roll(np.take(A, x, axis=ax), (step*u*x) % M, axis=-1)
            parts.append(acc)
        A = np.stack(parts, axis=ax)
    Z = zero_test(A, M)
    return [b for b in itertools.product(range(5), repeat=k) if Z[b]]
def vec(stats, a):
    L = [0]*NS
    for c, s in zip(a, stats): L[s] = (L[s] + c) % 125
    return L
def show(stats, L):
    return " + ".join(f"{L[s]}*{NAMES[s]}" for s in stats if L[s])
if __name__ == "__main__":
    n = int(sys.argv[1]); stats = [int(x) for x in sys.argv[2].split(",")]
    _, lines = run5(n, stats)
    print(f"n={n}: {len(lines)} lines mod 5")
    tot25 = []
    for a5 in lines:
        L = vec(stats, a5)
        bs = lift(n, stats, L, 25)
        # lifts are counted up to the units u = 1 mod 5 of Z/25 (they act as b -> b + j*a5)
        print(f"  mod 5 line {show(stats, L)}: {len(bs)} lifts b mod 5 survive mod 25")
        for b in bs[:10]:
            L2 = [(L[i] + 5*bb) % 125 for i, bb in zip(range(NS), [0]*NS)]
            L2 = list(L)
            for c, s in zip(b, stats): L2[s] = (L2[s] + 5*c) % 125
            print("     ", show(stats, L2))
        tot25 += [(L, b) for b in bs]
    print("total mod-25 survivors:", len(tot25))
