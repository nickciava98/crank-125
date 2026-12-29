"""Pieces of P_n by the 5-core size mod 25 (equivalently s = sum |Q_i| mod 5): T_j(n) = sum_{s = j mod 5} a5(n - 5s) W(s),
W(s) = [q^s] P(q)^5. Checks T_j(n) mod 125 on the progressions 125k + 74, 99, 124 (13/12/2026), exact integers.
Usage: python3 piece_div.py K"""
import sys
from ctk import pvec

K = int(sys.argv[1])
N = 125 * K + 124
# a5 from the product (q^5;q^5)^5/(q;q)
p = pvec(N)
e = [0] * (N + 1)  # (q^5;q^5)^5 coefficients
e[0] = 1
for k in range(1, N // 5 + 1):
    for _ in range(5):
        for m in range(N, 5 * k - 1, -1):
            e[m] -= e[m - 5 * k]
a5 = [sum(e[j] * p[m - j] for j in range(0, m + 1, 5)) for m in range(N + 1)]
W = [0] * (N // 5 + 1)
M = N // 5
P5 = [1] + [0] * M
for _ in range(5):
    P5 = [sum(P5[i] * p[s - i] for i in range(s + 1)) for s in range(M + 1)]
bad = 0
for k in range(K + 1):
    for r in (74, 99, 124):
        n = 125 * k + r
        T = [0] * 5
        for s in range(n // 5 + 1):
            T[s % 5] += a5[n - 5 * s] * P5[s]
        assert sum(T) == p[n]
        res = [x % 125 for x in T]
        if any(res):
            bad += 1
            print('n=%d: T_j mod 125 = %s' % (n, res))
print('checked n = 125k + {74, 99, 124}, k <= %d: %d with some T_j not divisible by 125' % (K, bad))
