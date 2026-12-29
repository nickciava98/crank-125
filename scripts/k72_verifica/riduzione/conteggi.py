"""|A0|, |A_b|, |B| from their definitions (exact integer series) vs Prop. WB (Watson basis) and p(25K+24)/25."""
MMAX = 40
NMAX = 5 * MMAX + 4
L = 25 * MMAX + 24


def mul(a, b, n):
    c = [0] * (n + 1)
    for i, x in enumerate(a[: n + 1]):
        if x:
            for j, y in enumerate(b[: n + 1 - i]):
                c[i + j] += x * y
    return c


def euler(n, step=1):
    e = [0] * (n + 1)
    e[0] = 1
    for k in range(step, n + 1, step):
        for m in range(n, k - 1, -1):
            e[m] -= e[m - k]
    return e


def inv(a, n):
    b = [0] * (n + 1)
    b[0] = 1 // a[0]
    for m in range(1, n + 1):
        b[m] = -sum(a[j] * b[m - j] for j in range(1, m + 1)) // a[0]
    return b


def power(a, k, n):
    r = [1] + [0] * n
    for _ in range(k):
        r = mul(r, a, n)
    return r


p = [0] * (L + 1)
p[0] = 1
for k in range(1, L + 1):
    for m in range(k, L + 1):
        p[m] += p[m - k]

E = euler(NMAX)
E5 = euler(NMAX, 5)
cores = mul(power(E5, 5, NMAX), p, NMAX)
# 5-tuples by size and sum i|Q_i| mod 5
F = [[0] * 5 for _ in range(NMAX + 1)]
F[0][0] = 1
for i in range(5):
    G = [[0] * 5 for _ in range(NMAX + 1)]
    for m in range(NMAX + 1):
        for r in range(5):
            if F[m][r]:
                for a in range(NMAX + 1 - m):
                    G[m + a][(r + i * a) % 5] += F[m][r] * p[a]
    F = G
A = {}
for K in range(MMAX + 1):
    N = 5 * K + 4
    A[K] = [sum(cores[N - m] * F[m][b] for m in range(N + 1) if m % 5) for b in range(5)]
Bc = []
for Mv in range(MMAX + 1):
    Bc.append(sum(cores[Mv - j] * sum(F[5 * j]) for j in range(Mv + 1)))

# Watson basis x_k(M) = [q^M] q^k E(q^5)^{6k+6} / E(q)^{6k+7}
Einv = inv(E[: MMAX + 1], MMAX)
x = []
for k in range(5):
    s = mul(power(E5[: MMAX + 1], 6 * k + 6, MMAX), power(Einv, 6 * k + 7, MMAX), MMAX)
    x.append([0] * k + s[: MMAX + 1 - k])
Bw = [x[0][m] + 500 * x[1][m] + 25000 * x[2][m] + 390625 * x[3][m] + 1953125 * x[4][m] for m in range(MMAX + 1)]
Aw = [62 * x[0][m] + 6000 * x[1][m] + 171875 * x[2][m] + 1953125 * x[3][m] + 7812500 * x[4][m] for m in range(MMAX + 1)]

bad = 0
for K in range(MMAX + 1):
    n = 25 * K + 24
    ok = (A[K][0] == Aw[K] and Bc[K] == Bw[K] and A[K][0] + Bc[K] == p[n] // 25 and p[n] % 25 == 0
          and len(set(A[K])) == 1 and (A[K][0] - 2 * Bc[K]) % 5 == 0)
    bad += not ok
    if K <= 6 or not ok:
        print(f"K={K} n={n} |A_b|={A[K]} |B|={Bc[K]} WB: A0={Aw[K]} B={Bw[K]} p(n)/25={p[n] // 25} "
              f"|A0|+|B|={A[K][0] + Bc[K]} |A_b|-2|B| mod5={(A[K][0] - 2 * Bc[K]) % 5} {'OK' if ok else 'FAIL'}")
print(f"K=0..{MMAX}: all checks (A_b equal for b=0..4, A0=WB, B=WB, sum=p/25, A_b=2B mod 5) failures: {bad}")
print("5 | |A0| and 5 | |B| for all K = 2,3,4 mod 5 (K<=40):",
      all(A[K][0] % 5 == 0 and Bc[K] % 5 == 0 for K in range(MMAX + 1) if K % 5 in (2, 3, 4)))
print("x0 mod 5 at M=2,3,4 mod 5 vanishes:", all(x[0][m] % 5 == 0 for m in range(MMAX + 1) if m % 5 in (2, 3, 4)))
