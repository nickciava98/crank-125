import itertools
import math
import sys

KMAX2 = 40
NMAX = 5 * KMAX2 + 4


def leg5(d):
    r = d % 5
    return 0 if r == 0 else (1 if r in (1, 4) else -1)


def a5(n):
    m = n + 1
    return sum(leg5(d) * (m // d) for d in range(1, m + 1) if m % d == 0)


# cores: A[n][r], r = sum i^2 c_i mod 5
R = int(math.isqrt(2 * (NMAX + 1) // 5)) + 2
A = [[0] * 5 for _ in range(NMAX + 1)]
for c0, c1, c2, c3 in itertools.product(range(-R, R + 1), repeat=4):
    c = (c0, c1, c2, c3, -(c0 + c1 + c2 + c3))
    s2 = sum(x * x for x in c)
    num = 5 * s2 + 2 * sum(i * c[i] for i in range(5))
    assert num % 2 == 0 and num >= 0
    n = num // 2
    if n <= NMAX:
        A[n][sum(i * i * c[i] for i in range(5)) % 5] += 1
core_ok = all(sum(A[n]) == a5(n) for n in range(NMAX + 1))
print("P0 cores |kappa| vs a5(n), n<=%d: %s" % (NMAX, "PASS" if core_ok else "FAIL"))

# necklaces: DP over m in N^5 with state (sum i m_i mod5, sum i^2 m_i mod5), then min=0 via shift
TMAX = NMAX
G = [[[0] * 5 for _ in range(5)] for _ in range(TMAX + 1)]
G[0][0][0] = 1
for i in range(5):
    for k in range(1, TMAX + 1):
        for a in range(5):
            for b in range(5):
                G[k][(a + i) % 5][(b + i * i) % 5] += G[k - 1][a][b]
NK = [[0] * 5 for _ in range(TMAX + 1)]
for k in range(TMAX + 1):
    for b in range(5):
        NK[k][b] = G[k][0][b] - (G[k - 5][0][b] if k >= 5 else 0)

# direct enumeration k<=30 (point 3 and count check)
lemma = {1: {0: 1}, 4: {0: -1}, 2: {0: 1, 2: 1, 3: 1}, 3: {1: 1, 4: 1}}
cnt_ok = True
lem_ok = True
for k in range(1, 31):
    dist = [0] * 5
    tot = 0
    for m in itertools.product(range(k + 1), repeat=4):
        s = sum(m)
        if s > k:
            continue
        mm = m + (k - s,)
        if min(mm) != 0 or sum(i * mm[i] for i in range(5)) % 5:
            continue
        tot += 1
        dist[sum(i * i * mm[i] for i in range(5)) % 5] += 1
    if tot != (k ** 3 + 5 * k) // 6 or (k ** 3 + 5 * k) % 6:
        cnt_ok = False
    if dist != NK[k]:
        cnt_ok = False
        print("DP mismatch k", k)
    if k % 5:
        e = lemma[k % 5]
        ex = [e.get(v, 0) for v in range(5)]
        u = [dist[v] - ex[v] for v in range(5)]
        if len(set(u)) != 1:
            lem_ok = False
            print("Lemma N FAIL k=%d dist=%s" % (k, dist))
    if k <= 9 or k in (29, 30):
        print("  k=%2d count=%5d dist=%s" % (k, tot, dist))
print("P1a count necklaces == (k^3+5k)/6, k<=30, and DP==enumeration: %s" % ("PASS" if cnt_ok else "FAIL"))
print("P3 Lemma N by enumeration k<=30: %s" % ("PASS" if lem_ok else "FAIL"))
# Lemma N also on the DP up to TMAX
lem_ok2 = True
for k in range(1, TMAX + 1):
    if k % 5:
        e = lemma[k % 5]
        u = [NK[k][v] - e.get(v, 0) for v in range(5)]
        if len(set(u)) != 1:
            lem_ok2 = False
print("P3 Lemma N by DP k<=%d: %s" % (TMAX, "PASS" if lem_ok2 else "FAIL"))

# B[t][v] (true necklace distribution, no lemma), 5 does not divide t
B = [[0] * 5 for _ in range(TMAX + 1)]
for t in range(1, TMAX + 1):
    if t % 5 == 0:
        continue
    for k in range(1, t + 1):
        if t % k == 0:
            for v in range(5):
                B[t][v] += NK[k][v]

# terminal F(q) = prod C(q^{25^j})
F = [0] * (NMAX + 1)
F[0] = 1
p = 1
while p <= NMAX:
    Cs = [0] * (NMAX + 1)
    for n in range(0, NMAX // p + 1):
        Cs[n * p] = a5(n)
    F = [sum(F[i] * Cs[N - i] for i in range(N + 1)) for N in range(NMAX + 1)]
    p *= 25

# joint distribution of (r = sum i^2 c_i, v = sum i^2 m_i) on R1'(N)
def joint(N):
    J = [[0] * 5 for _ in range(5)]
    for tau in range(0, N // 5 + 1):
        f = F[tau]
        if not f:
            continue
        rest = N - 5 * tau
        for t in range(1, rest + 1):
            if t % 5 == 0:
                continue
            n = rest - t
            for r in range(5):
                if A[n][r]:
                    for v in range(5):
                        J[r][v] += f * A[n][r] * B[t][v]
    return J

exp_card = [37, 679, 4990, 22625, 80160]
card = []
for K in range(5):
    J = joint(5 * K + 4)
    card.append(sum(map(sum, J)))
print("P1 cardinalities R1'(5K+4), K=0..4: %s -> %s" % (card, "PASS" if card == exp_card else "FAIL"))

ok2 = True
for K in range(KMAX2 + 1):
    J = joint(5 * K + 4)
    tot = sum(map(sum, J))
    bad = []
    for al in range(1, 5):
        for j in range(1, 5):
            d = [0] * 5
            for r in range(5):
                for v in range(5):
                    d[(al * r + j * v) % 5] += J[r][v]
            if len(set(d)) != 1:
                bad.append((al, j, d))
    expect_eq = K % 5 in (2, 3, 4)
    good = (len(bad) == 0) if expect_eq else (len(bad) == 16)
    ok2 &= good
    ex = "" if not bad else " es.(a,j)=(%d,%d) dist=%s" % bad[0]
    print("  K=%2d N=%3d |R1'|=%d nonequid pairs=%2d/16 %s%s" % (K, 5 * K + 4, tot, len(bad), "ok" if good else "!!", ex))
print("P2 equidistribution K<=%d (eq iff K mod 5 in {2,3,4}, all 16 pairs): %s" % (KMAX2, "PASS" if ok2 else "FAIL"))
