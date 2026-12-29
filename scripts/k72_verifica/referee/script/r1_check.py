# Independent check of Theorem C125 on R_1(K): exact distribution of
# Q(c(kappa')) + Q(m) mod 5, mod two primes, no use of Lemma N or modularity.
import sys, itertools
import numpy as np
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 623
NMAX = 5 * KMAX + 4
PR = [2147483629, 2147483587]

def cores(nmax):
    # GKS: n in Z^5, sum 0, |kappa| = 5/2 |n|^2 + b.n
    out = []
    R = int((2 * nmax / 5) ** 0.5) + 3
    for n1 in range(-R, R + 1):
        for n2 in range(-R, R + 1):
            for n3 in range(-R, R + 1):
                for n4 in range(-R, R + 1):
                    n0 = -(n1 + n2 + n3 + n4)
                    v = (n0, n1, n2, n3, n4)
                    s2 = sum(x * x for x in v)
                    sz = 5 * s2 // 2 + sum(i * x for i, x in enumerate(v))
                    if sz <= nmax:
                        out.append((sz, v))
    return out

def a5(nmax):
    # C = E(q^5)^5/E(q)
    c = [0] * (nmax + 1); c[0] = 1
    for k in range(1, nmax + 1):  # 1/E
        for i in range(k, nmax + 1):
            c[i] += c[i - k]
    for k in range(1, nmax // 5 + 1):  # times (1-q^{5k})^5
        for _ in range(5):
            for i in range(nmax, 5 * k - 1, -1):
                c[i] -= c[i - 5 * k]
    return c

def main():
    cl = cores(NMAX)
    cnt = [0] * (NMAX + 1)
    for sz, v in cl:
        cnt[sz] += 1
    ref = a5(NMAX)
    assert cnt == ref, "core size formula mismatch"
    print("cores:", len(cl), "size formula matches a_5 up to", NMAX)
    # cores distribution by Q
    Acore = np.zeros((NMAX + 1, 5), dtype=object)
    Acore[:] = 0
    for sz, v in cl:
        Acore[sz, sum(i * i * x for i, x in enumerate(v)) % 5] += 1
    # necklace counts: F[k][s1][s2] for m in N^5 sum k
    F = np.zeros((NMAX + 1, 5, 5), dtype=object); F[:] = 0
    F[0, 0, 0] = 1
    for i in range(5):
        G = F.copy()
        for k in range(1, NMAX + 1):
            G[k] = G[k] + np.roll(np.roll(G[k - 1], i % 5, axis=0), (i * i) % 5, axis=1)
        F = G
    distk = np.zeros((NMAX + 1, 5), dtype=object); distk[:] = 0
    for k in range(1, NMAX + 1):
        if k % 5 == 0: continue
        d = F[k, 0, :] - (F[k - 5, 0, :] if k >= 5 else 0)
        distk[k] = d
    # sanity: total (k^3+5k)/6 and Lemma N shape
    e = {1: [1,0,0,0,0], 4: [-1,0,0,0,0], 2: [1,0,1,1,0], 3: [0,1,0,0,1]}
    for k in range(1, 200):
        if k % 5 == 0: continue
        d = list(distk[k])
        assert sum(d) == (k ** 3 + 5 * k) // 6, k
        diff = [d[v] - e[k % 5][v] for v in range(5)]
        assert len(set(diff)) == 1, (k, d)
    print("Lemma N shape and (k^3+5k)/6 verified for k<200 (brute force DP)")
    neck = np.zeros((NMAX + 1, 5), dtype=object); neck[:] = 0
    for t in range(1, NMAX + 1):
        if t % 5 == 0: continue
        for k in range(1, t + 1):
            if t % k == 0:
                neck[t] = neck[t] + distk[k]
    for p in PR:
        A = np.array([[int(x) % p for x in r] for r in Acore], dtype=np.int64)
        Bn = np.array([[int(x) % p for x in r] for r in neck], dtype=np.int64)
        # D[N] = sum_{a+t=N} A[a] (*) Bn[t], cyclic conv over Z/5, only N = 5M+4 needed
        D = np.zeros((KMAX + 1, 5), dtype=np.int64)
        for M in range(KMAX + 1):
            Nn = 5 * M + 4
            acc = np.zeros(5, dtype=np.int64)
            Aa = A[:Nn + 1]
            Bb = Bn[Nn::-1]
            for u in range(5):
                for w in range(5):
                    acc[(u + w) % 5] = (acc[(u + w) % 5] + int((Aa[:, u].astype(object) * Bb[:, w].astype(object)).sum()) % p) % p
            D[M] = acc
        # times 1/E(q) (pi contributes q^{|pi|} after U_5)
        pp = [0] * (KMAX + 1); pp[0] = 1
        for k in range(1, KMAX + 1):
            for i in range(k, KMAX + 1):
                pp[i] = (pp[i] + pp[i - k]) % p
        bad = []
        for K in range(KMAX + 1):
            acc = [0] * 5
            for M in range(K + 1):
                for v in range(5):
                    acc[v] = (acc[v] + pp[K - M] * int(D[M, v])) % p
            eq = len(set(acc)) == 1
            if K % 5 in (2, 3, 4) and not eq:
                bad.append(K)
            if K % 5 in (0, 1) and eq and K > 0:
                print("  note: equidistributed also at K=", K)
        print("prime", p, "K<=", KMAX, "failures at K=2,3,4 mod 5:", bad[:20])

main()
