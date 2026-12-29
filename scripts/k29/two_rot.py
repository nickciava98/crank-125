"""Planner gap: on the 6-tuples of 5-cores (x_0..x_5) of total N whose size residues mod 5 form the multiset R,
pair two rotation statistics.  For a slot a, the other five slots j_0 < ... < j_4 (labels) have total S_a; if
S_a != 0 mod 5, rho_a = S_a^{-1} * sum_k k * s_{j_k} mod 5 increases by 1 under the rotation of those five slots.
a = the slot with the unique residue u, b = the slot with the unique residue v.  Joint law of (rho_a, rho_b) over
the class (weight prod a5(s_i)), exact integers.  Usage: python3 two_rot.py"""
import itertools
from collections import Counter
def a5_series(L):
    num = [0]*(L+1); num[0] = 1
    for m in range(1, L//5+1):
        for _ in range(5):
            for i in range(L, 5*m-1, -1): num[i] -= num[i-5*m]
    for m in range(1, L+1):
        for i in range(m, L+1): num[i] += num[i-m]
    return num
def run(R, u, v, N, a5):
    cnt = Counter(); tot = 0
    def rec(pre, rem):
        nonlocal tot
        if len(pre) == 5:
            s = pre + (rem,)
            if a5[rem] == 0: return
            if sorted(x % 5 for x in s) != sorted(R): return
            w = 1
            for x in s: w *= a5[x]
            res = [x % 5 for x in s]
            a = res.index(u); b = res.index(v)
            st = []
            for c in (a, b):
                J = [j for j in range(6) if j != c]; S = sum(s[j] for j in J) % 5
                assert S
                st.append((pow(S, -1, 5) * sum(k * s[j] for k, j in enumerate(J))) % 5)
            cnt[tuple(st)] += w; tot += w
            return
        for x in range(rem + 1):
            if a5[x]: rec(pre + (x,), rem - x)
    rec((), N)
    vals = [cnt[(i, j)] for i in range(5) for j in range(5)]
    eq = len(set(vals)) == 1
    return tot, eq, sorted(set(v % 25 for v in vals)), vals
for N in (24, 49, 74):
    a5 = a5_series(N)
    for R, u, v in (((0,0,0,0,1,3), 1, 3), ((0,2,3,3,3,3), 0, 2)):
        tot, eq, m25, vals = run(R, u, v, N, a5)
        print(N, R, "class size", tot, "mod 25:", tot % 25, "(rho_a, rho_b) equidistributed:", eq, "values mod 25:", m25, flush=True)
