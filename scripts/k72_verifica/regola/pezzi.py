#!/usr/bin/env python3
"""Exact per-piece count of crank_125 classes at n = 25K+24 (written for n=199, also run at 74, 99, 124).

Pieces of one Garvan cell (Prop. AB, D; Theorem C125):
  A-free : elements of A_0 whose T uses >= 2 part sizes        -> |A-free|/5 per value (free Z/5 action)
  R1     : elements of A_0 whose T uses 1 part size              -> enumerated with weights p(|pi|)
  B-nc   : B with Q not constant                                 -> |B-nc|/5 per value (rotation statistic)
  B-c    : B with Q = (R,...,R)                                  -> enumerated (kappa'', R)
Usage: pezzi.py n   (prints a report)
"""
import sys

from crank125_new import FB, abacus, core_size, partitions_revlex, qmom


def series_inv_euler_power(e, L):
    """coefficients of 1/E(q)^e up to q^L"""
    c = [1] + [0] * L
    for _ in range(e):
        for k in range(1, L + 1):
            for m in range(k, L + 1):
                c[m] += c[m - k]
    return c


def cores_by_size(L):
    out = {}
    R = 8
    while True:
        found_edge = False
        out = {}
        rng = range(-R, R + 1)
        for c1 in rng:
            for c2 in rng:
                for c3 in rng:
                    for c4 in rng:
                        c = (-(c1 + c2 + c3 + c4), c1, c2, c3, c4)
                        s = core_size(c)
                        if s <= L:
                            out.setdefault(s, []).append(c)
                            if max(abs(x) for x in c[1:]) == R:
                                found_edge = True
        if not found_edge:
            return out
        R += 4


def necklace_hist(kmax):
    """H[k][v] = # m in N^5, min 0, sum k, sum i m_i = 0 mod 5, Q(m)=v"""
    H = {}
    for k in range(1, kmax + 1):
        if k % 5 == 0:
            continue
        h = [0] * 5
        for m0 in range(k + 1):
            for m1 in range(k - m0 + 1):
                for m2 in range(k - m0 - m1 + 1):
                    for m3 in range(k - m0 - m1 - m2 + 1):
                        m = (m0, m1, m2, m3, k - m0 - m1 - m2 - m3)
                        if min(m) == 0 and sum(i * m[i] for i in range(5)) % 5 == 0:
                            h[qmom(m)] += 1
        assert sum(h) == (k ** 3 + 5 * k) // 6, (k, sum(h))
        H[k] = h
    return H


def main(n):
    assert n % 25 == 24
    K = (n - 24) // 25
    N = (n - 4) // 5
    M = K
    assert M % 5 in (2, 3, 4)
    L = N + 5
    p = series_inv_euler_power(1, max(n, L))
    p5 = series_inv_euler_power(5, L)
    cores = cores_by_size(L)
    a5 = [len(cores.get(s, [])) for s in range(L + 1)]
    check_a5 = series_inv_euler_power(1, L)
    # a5 via generating function E(q^5)^5/E(q): multiply 1/E by E(q^5)^5
    e5 = [1] + [0] * L
    for _ in range(5):
        for k in range(1, L // 5 + 1):
            for m in range(L, 5 * k - 1, -1):
                e5[m] -= e5[m - 5 * k]
    a5gf = [sum(e5[i] * check_a5[m - i] for i in range(m + 1)) for m in range(L + 1)]
    assert a5 == a5gf, "core enumeration incomplete"

    A0 = 0
    for w in range(1, N + 1):
        if w % 5:
            assert p5[w] % 5 == 0
            A0 += a5[N - w] * p5[w] // 5
    Btot = sum(a5[M - u] * p5[5 * u] for u in range(M + 1))
    Bc_tot = sum(a5[M - u] * p[u] for u in range(M + 1))
    Bnc = Btot - Bc_tot
    print("n=%d K=%d N=%d M=%d  p(n)=%d" % (n, K, N, M, p[n]))
    print("|A_0| = %d   |B| = %d   25(|A_0|+|B|) = %d   equal to p(n): %s" % (A0, Btot, 25 * (A0 + Btot), 25 * (A0 + Btot) == p[n]))

    H = necklace_hist(N)
    R1 = [0] * 5
    R1tot = 0
    for s, cl in cores.items():
        if s > N:
            continue
        qc = [0] * 5
        for c in cl:
            qc[qmom(c)] += 1
        for nu in range(1, N - s + 1):
            for k in range(1, (N - s) // nu + 1):
                if (nu * k) % 5 == 0 or (N - s - nu * k) % 5:
                    continue
                wt = p[(N - s - nu * k) // 5]
                h = H[k]
                for v1 in range(5):
                    for v2 in range(5):
                        R1[(v1 + v2) % 5] += wt * qc[v1] * h[v2]
                R1tot += wt * len(cl) * sum(h)
    assert sum(R1) == R1tot
    Afree = A0 - R1tot
    print("|R_1| = %d  R_1 by value = %s" % (R1tot, R1))
    print("|A_free| = |A_0|-|R_1| = %d   divisible by 5: %s" % (Afree, Afree % 5 == 0))

    Bc = [0] * 5
    coef, k0 = FB[M % 5]
    for u in range(M + 1):
        for R in partitions_revlex(u):
            rc, _ = abacus(R)
            for c in cores.get(M - u, []):
                xs = list(c[1:5]) + list(rc[1:5])
                Bc[(sum(a * x for a, x in zip(coef, xs)) + k0) % 5] += 1
    assert sum(Bc) == Bc_tot
    print("|B-c| = %d  B-c by value = %s" % (Bc_tot, Bc))
    print("|B-nc| = |B|-|B-c| = %d   divisible by 5: %s" % (Bnc, Bnc % 5 == 0))
    per = [Afree // 5 + R1[v] + Bnc // 5 + Bc[v] for v in range(5)]
    print("per cell and value v: A_free/5 + R1[v] + B_nc/5 + B_c[v] = %s" % per)
    print("p(n)/125 = %s   all equal: %s" % (p[n] / 125 if p[n] % 125 else p[n] // 125, all(x * 125 == p[n] for x in per)))
    print("PIECES %d %d %d %d %d %s %s" % (n, Afree, R1tot, Bnc, Bc_tot, R1, Bc))


if __name__ == "__main__":
    main(int(sys.argv[1]))
