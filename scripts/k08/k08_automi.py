# Row 4: additive weighted automata on E_n = W_n \ ordered words.
# Automaton: states 0..s-1, start 0, delta: (q, x) -> q' (x in {1,2}); weights a[q,x] and final f[q] in Z/M.
# s(w) = sum of a along the run + f[end state].  Exact law on E_n = law on W_n (transfer matrix) minus law on the
# ordered words 1^a0 (2 1^t1)(2 1^t2)... with t1 <= t2 <= ... (partitions), by dynamic programming.
import sys, itertools, numpy as np
from collections import defaultdict
def dist(n, s, delta, a, f, M):
    """Exact histogram (length M) of the statistic on E_n."""
    # W_n: H[m][q] = histogram vector
    W = [[None]*s for _ in range(n+1)]
    for m in range(n+1):
        for q in range(s): W[m][q] = [0]*M
    W[0][0][0] = 1
    for m in range(n+1):
        for q in range(s):
            h = W[m][q]
            if not any(h): continue
            for x in (1, 2):
                if m + x <= n:
                    q2 = delta[q][x-1]; w = a[q][x-1]; t = W[m+x][q2]
                    for r in range(M):
                        if h[r]: t[(r+w) % M] += h[r]
    tot = [0]*M
    for q in range(s):
        for r in range(M): tot[(r + f[q]) % M] += W[n][q][r]
    # ordered words
    def run(q, word):
        w = 0
        for x in word: w += a[q][x-1]; q = delta[q][x-1]
        return q, w
    S = defaultdict(int)   # (q, m, r) -> count, before the blocks
    for a0 in range(n+1):
        q, w = run(0, [1]*a0); S[(q, a0, w % M)] += 1
    for t in range(0, n-1):
        L = t + 2
        S2 = defaultdict(int)
        for (q, m, r), c in S.items():
            qq, mm, rr = q, m, r
            while True:
                S2[(qq, mm, rr)] += c
                if mm + L > n: break
                qq2, w = run(qq, [2] + [1]*t)
                qq, mm, rr = qq2, mm + L, (rr + w) % M
        S = S2
    for (q, m, r), c in S.items():
        if m == n: tot[(r + f[q]) % M] -= c
    return tot
def equi(h, M): return len(set(h)) == 1
if __name__ == "__main__":
    # sanity: number of words in E_n
    from math import comb
    n = 24
    h = dist(n, 1, [[0, 0]], [[0, 1]], [0], 5)
    print("E_24 =", sum(h), "(F(25) - p(24) = 75025 - 1575 = 73450)", h)
