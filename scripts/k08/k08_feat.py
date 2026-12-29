# Row 4, exact feature laws.  For an automaton (s states, start 0, delta), the features of a word are
# N[q,x] = number of x-transitions taken from state q (2s counts) and the end state.  A weighted statistic is
# a.N + f[end].  feat_law(n, s, delta, Mf, L, Mc) returns the exact joint law on E_n of
#   (end state, L.N mod Mc, N mod Mf)  as an int array of shape (s, Mc, Mf, ..., Mf).
import numpy as np, itertools
def feat_law(n, s, delta, Mf, L=None, Mc=1):
    k = 2*s
    if L is None: L = [0]*k
    shape = (n+1, s, Mc) + (Mf,)*k
    def idx(q, x): return 2*q + (x-1)
    def step(arr, q, x):
        """apply one transition (q, x) to a (Mc, Mf^k) array: roll comb by L, feature axis by 1"""
        i = idx(q, x)
        out = np.roll(arr, L[i] % Mc, axis=0) if Mc > 1 and L[i] % Mc else arr
        return np.roll(out, 1, axis=1+i)
    # words W_n
    W = np.zeros(shape, dtype=np.int64); W[0, 0, 0][(0,)*k] = 1
    for m in range(n+1):
        for q in range(s):
            a = W[m, q]
            if not a.any(): continue
            for x in (1, 2):
                if m + x <= n:
                    W[m+x, delta[q][x-1]] += step(a, q, x)
    tot = W[n].copy()
    # ordered words: 1^a0 then blocks 2 1^t with t non-decreasing
    S = np.zeros(shape, dtype=np.int64)
    cur = np.zeros(shape[2:], dtype=np.int64); cur[0][(0,)*k] = 1; q = 0
    for a0 in range(n+1):
        S[a0, q] += cur
        if a0 < n: cur = step(cur, q, 1); q = delta[q][0]
    for t in range(0, n-1):
        Lb = t + 2
        acc = S.copy(); T = S
        while True:
            T2 = np.zeros(shape, dtype=np.int64); any_ = False
            for q in range(s):
                for m in range(0, n+1-Lb):
                    a = T[m, q]
                    if not a.any(): continue
                    any_ = True
                    qq = q; b = step(a, qq, 2); qq = delta[qq][1]
                    for _ in range(t): b = step(b, qq, 1); qq = delta[qq][0]
                    T2[m+Lb, qq] += b
            if not any_: break
            acc += T2; T = T2
        S = acc
    tot -= S[n]
    return tot
def brute_law(n, s, delta, Mf):
    """Brute force on E_n (small n) for checking."""
    from itertools import product
    k = 2*s; out = np.zeros((s, 1) + (Mf,)*k, dtype=np.int64)
    def words(m):
        if m == 0: yield (); return
        for x in (1, 2):
            if x <= m:
                for w in words(m-x): yield (x,) + w
    for w in words(n):
        # ordered?
        tails = []; i = 0
        while i < len(w) and w[i] == 1: i += 1
        cnt = None
        rest = w[i:]; tl = []
        for x in rest:
            if x == 2: tl.append(0)
            else: tl[-1] += 1
        if all(tl[j] <= tl[j+1] for j in range(len(tl)-1)): continue
        N = [0]*k; q = 0
        for x in w: N[2*q + x-1] += 1; q = delta[q][x-1]
        out[(q, 0) + tuple(v % Mf for v in N)] += 1
    return out
if __name__ == "__main__":
    import random
    random.seed(3)
    for s in (1, 2):
        for _ in range(3):
            delta = [[random.randrange(s) for _ in range(2)] for _ in range(s)]
            for n in (9, 14):
                A = feat_law(n, s, delta, 5); B = brute_law(n, s, delta, 5)
                print(s, delta, n, (A == B).all(), int(A.sum()))

def feat_law_fast(n, s, delta, Mf, L=None, Mc=1):
    """Same result as feat_law, vectorised over the sum m and with one multi-axis roll per block."""
    k = 2*s
    if L is None: L = [0]*k
    shape = (n+1, s, Mc) + (Mf,)*k
    def path(q, word):
        inc = [0]*k
        for x in word: inc[2*q + x-1] += 1; q = delta[q][x-1]
        return q, inc
    def shift(arr, inc, lead):
        """roll arr (axes: lead extra axes, then comb, then k features) by the increment vector."""
        c = sum(l*i for l, i in zip(L, inc)) % Mc
        sh = [c] + [i % Mf for i in inc]; ax = list(range(lead, lead + 1 + k))
        nz = [(x, a) for x, a in zip(sh, ax) if x]
        if not nz: return arr
        return np.roll(arr, [x for x, _ in nz], axis=[a for _, a in nz])
    W = np.zeros(shape, dtype=np.int64); W[0, 0, 0][(0,)*k] = 1
    for m in range(n+1):
        for q in range(s):
            a = W[m, q]
            if not a.any(): continue
            for x in (1, 2):
                if m + x <= n:
                    q2, inc = path(q, [x]); W[m+x, q2] += shift(a, inc, 0)
    tot = W[n].copy()
    S = np.zeros(shape, dtype=np.int64)
    for a0 in range(n+1):
        q, inc = path(0, [1]*a0)
        e = np.zeros(shape[2:], dtype=np.int64); e[(0,)*(k+1)] = 1
        S[a0, q] += shift(e, inc, 0)
    for t in range(0, n-1):
        Lb = t + 2
        blk = [path(q, [2] + [1]*t) for q in range(s)]
        acc = S.copy(); T = S
        while T[:n+1-Lb].any():
            T2 = np.zeros(shape, dtype=np.int64)
            for q in range(s):
                e, inc = blk[q]
                T2[Lb:, e] += shift(T[:n+1-Lb, q], inc, 1)
            acc += T2; T = T2
        S = acc
    tot -= S[n]
    return tot

def feat_law_rev(n, s, delta, Mf, L=None, Mc=1):
    """Same law for the automaton reading the word from right to left: the read words are the reversals,
    W_n is closed under reversal, and an ordered word reversed is (1^{t_r} 2)...(1^{t_1} 2) 1^{a0},
    t_r >= ... >= t_1 >= 0, a0 >= 0."""
    k = 2*s
    if L is None: L = [0]*k
    shape = (n+1, s, Mc) + (Mf,)*k
    def path(q, word):
        inc = [0]*k
        for x in word: inc[2*q + x-1] += 1; q = delta[q][x-1]
        return q, inc
    def shift(arr, inc, lead):
        c = sum(l*i for l, i in zip(L, inc)) % Mc
        sh = [c] + [i % Mf for i in inc]; ax = list(range(lead, lead + 1 + k))
        nz = [(x, a) for x, a in zip(sh, ax) if x]
        if not nz: return arr
        return np.roll(arr, [x for x, _ in nz], axis=[a for _, a in nz])
    W = np.zeros(shape, dtype=np.int64); W[0, 0, 0][(0,)*k] = 1
    for m in range(n+1):
        for q in range(s):
            a = W[m, q]
            if not a.any(): continue
            for x in (1, 2):
                if m + x <= n:
                    q2, inc = path(q, [x]); W[m+x, q2] += shift(a, inc, 0)
    tot = W[n].copy()
    S = np.zeros(shape, dtype=np.int64); S[0, 0, 0][(0,)*k] = 1
    for t in range(n-2, -1, -1):
        Lb = t + 2
        blk = [path(q, [1]*t + [2]) for q in range(s)]
        acc = S.copy(); T = S
        while T[:n+1-Lb].any():
            T2 = np.zeros(shape, dtype=np.int64)
            for q in range(s):
                e, inc = blk[q]
                T2[Lb:, e] += shift(T[:n+1-Lb, q], inc, 1)
            acc += T2; T = T2
        S = acc
    for m in range(n+1):
        for q in range(s):
            a = S[m, q]
            if not a.any(): continue
            e, inc = path(q, [1]*(n-m)); tot[e] -= shift(a, inc, 0)
    return tot
def brute_law_rev(n, s, delta, Mf):
    k = 2*s; out = np.zeros((s, 1) + (Mf,)*k, dtype=np.int64)
    def words(m):
        if m == 0: yield (); return
        for x in (1, 2):
            if x <= m:
                for w in words(m-x): yield (x,) + w
    for w in words(n):
        i = 0
        while i < len(w) and w[i] == 1: i += 1
        tl = []
        for x in w[i:]:
            if x == 2: tl.append(0)
            else: tl[-1] += 1
        if all(tl[j] <= tl[j+1] for j in range(len(tl)-1)): continue
        N = [0]*k; q = 0
        for x in reversed(w): N[2*q + x-1] += 1; q = delta[q][x-1]
        out[(q, 0) + tuple(v % Mf for v in N)] += 1
    return out
