"""Row 11: fibres of invariants of the 25-cores, Theorem W extended (exact integer counts).

A 25-core g of N <-> (kappa; kappa_0..kappa_4): 5-core and 5-quotient, all 5-cores, |g| = |kappa| + 5 S,
S = sum s_r, s_r = |kappa_r|.  The fibre of an invariant I(s_0..s_4) (|kappa| = N - 5S is determined by s) has
sum over s in the fibre of a5(N - 5S) * prod a5(s_r) elements.  An action of a group of order 125 that preserves I
is free only if every fibre of I is a multiple of 125 (orbits are free, fibres are unions of orbits).
Usage: python3 inv_fibers.py N [N ...]
"""
import sys
from collections import defaultdict


def a5_series(M):
    # a5(m) = [q^m] (q^5;q^5)^5 / (q;q)
    num = [0] * (M + 1); num[0] = 1
    for k in range(1, M // 5 + 1):  # multiply by (1 - q^{5k})^5
        for _ in range(5):
            for i in range(M, 5 * k - 1, -1):
                num[i] -= num[i - 5 * k]
    out = num[:]
    for k in range(1, M + 1):  # divide by (1 - q^k)
        for i in range(k, M + 1):
            out[i] += out[i - k]
    return out


def a25_series(M):
    num = [0] * (M + 1); num[0] = 1
    for k in range(1, M // 25 + 1):
        for _ in range(25):
            for i in range(M, 25 * k - 1, -1):
                num[i] -= num[i - 25 * k]
    out = num[:]
    for k in range(1, M + 1):
        for i in range(k, M + 1):
            out[i] += out[i - k]
    return out


INVARIANTS = {
    "S": lambda s, S: S,
    "S mod 25": lambda s, S: S % 25,
    "S mod 5": lambda s, S: S % 5,
    "ordered s_r mod 5": lambda s, S: tuple(x % 5 for x in s),
    "multiset s_r mod 5": lambda s, S: tuple(sorted(x % 5 for x in s)),
    "(S mod 25, multiset s_r mod 5)": lambda s, S: (S % 25, tuple(sorted(x % 5 for x in s))),
    "multiset s_r mod 25": lambda s, S: tuple(sorted(x % 25 for x in s)),
    "multiset s_r": lambda s, S: tuple(sorted(s)),
    "#{r: s_r = 0 mod 5}": lambda s, S: sum(1 for x in s if x % 5 == 0),
    "(S mod 5, #{r: s_r = 0 mod 5})": lambda s, S: (S % 5, sum(1 for x in s if x % 5 == 0)),
}


def run(N):
    a5 = a5_series(N)
    a25 = a25_series(N)
    Smax = N // 5
    fib = {k: defaultdict(int) for k in INVARIANTS}
    total = 0

    def rec(prefix, rem, w):
        nonlocal total
        if len(prefix) == 5:
            S = sum(prefix)
            v = w * a5[N - 5 * S]
            if v == 0:
                return
            total += v
            for k, f in INVARIANTS.items():
                fib[k][f(prefix, S)] += v
            return
        for x in range(rem + 1):
            if a5[x]:
                rec(prefix + (x,), rem - x, w * a5[x])

    rec((), Smax, 1)
    assert total == a25[N], (total, a25[N])
    print(f"N = {N}: a25(N) = {total} = {total % 125} mod 125")
    for k in INVARIANTS:
        vals = fib[k]
        bad = [(key, v % 125) for key, v in vals.items() if v % 125]
        bad.sort()
        print(f"  {k}: {len(vals)} fibres, not multiple of 125: {len(bad)}; e.g. {bad[:3]}")
    sys.stdout.flush()


if __name__ == "__main__":
    for N in map(int, sys.argv[1:] or ["124"]):
        run(N)
