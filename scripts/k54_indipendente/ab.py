import itertools

NMAX = 100
ENUM = 29


def partitions(n, m=None):
    if m is None:
        m = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def is_5core(lam):
    conj = [sum(1 for x in lam if x > j) for j in range(lam[0])] if lam else []
    for i, li in enumerate(lam):
        for j in range(li):
            if (li - j - 1) + (conj[j] - i - 1) + 1 == 5:
                return False
    return True


def is_5core_full(lam):
    conj = [sum(1 for x in lam if x > j) for j in range(lam[0])] if lam else []
    for i, li in enumerate(lam):
        for j in range(li):
            if ((li - j - 1) + (conj[j] - i - 1) + 1) % 5 == 0:
                return False
    return True


# method 1: partitions of n tested for hooks
core_enum = [0] * (ENUM + 1)
core_sets = {}
for n in range(ENUM + 1):
    s = set()
    for lam in partitions(n):
        if is_5core(lam):
            assert is_5core_full(lam)
            s.add(lam)
    core_sets[n] = s
    core_enum[n] = len(s)

# charges -> abacus -> partition; check size formula
def charge_size(c):
    return sum(5 * x * x for x in c) // 2 + sum(i * x for i, x in enumerate(c))


def charge_partition(c, m=30):
    beads = sorted([5 * k + i for i in range(5) for k in range(-m, c[i])], reverse=True)
    nb = len(beads)
    parts = [b - (nb - 1 - j) - (-5 * m) for j, b in enumerate(beads)]
    return tuple(p for p in parts if p > 0)


R = 6
charge_hits = {}
for c4 in itertools.product(range(-R, R + 1), repeat=4):
    c = c4 + (-sum(c4),)
    if abs(c[4]) > R:
        continue
    n = charge_size(c)
    if n <= ENUM:
        lam = charge_partition(c)
        assert sum(lam) == n, (c, lam, n)
        assert lam not in charge_hits
        charge_hits[lam] = c
for n in range(ENUM + 1):
    assert {l for l in charge_hits if sum(l) == n} == core_sets[n], n
print("size formula + abacus bijection checked for n <=", ENUM)

# method 2: generating function prod (1-q^{5n})^5/(1-q^n)
def gf_cores(N):
    a = [0] * (N + 1)
    a[0] = 1
    for n in range(1, N + 1):
        for k in range(n, N + 1):
            a[k] += a[k - n]
    for n in range(1, N // 5 + 1):
        for _ in range(5):
            for k in range(N, 5 * n - 1, -1):
                a[k] -= a[k - 5 * n]
    return a

core_gf = gf_cores(NMAX)
assert core_gf[:ENUM + 1] == core_enum
print("core counts n<=29:", core_enum)


def count_X(a, N, all_restricted=False):
    # poly: dict over (size, residue) as list[N+1][5]
    def mul(P, Q):
        R_ = [[0] * 5 for _ in range(N + 1)]
        for s1 in range(N + 1):
            for r1 in range(5):
                v = P[s1][r1]
                if not v:
                    continue
                for s2 in range(N + 1 - s1):
                    row = Q[s2]
                    for r2 in range(5):
                        if row[r2]:
                            R_[s1 + s2][(r1 + r2) % 5] += v * row[r2]
        return R_
    P = [[0] * 5 for _ in range(N + 1)]
    for n in range(N + 1):
        if n % 5 != 4:
            P[n][0] = a[n]
    for i in range(5):
        Q = [[0] * 5 for _ in range(N + 1)]
        for n in range(N + 1):
            if all_restricted and n % 5 == 4:
                continue
            Q[n][(i * n) % 5] = a[n]
        P = mul(P, Q)
    return [P[s][0] for s in range(N + 1)]


X_enum = count_X(core_enum, ENUM)
X_gf = count_X(core_gf, NMAX)
Xp_gf = count_X(core_gf, NMAX, True)
assert X_enum == X_gf[:ENUM + 1]

# literal tuple enumeration for S<=19
sizes = [n for n in range(20) for _ in range(core_enum[n])]
lit = {4: 0, 9: 0, 14: 0, 19: 0}
by = {n: core_enum[n] for n in range(20)}
def rec(idx, rem, acc_w, mult):
    pass
for S in lit:
    tot = 0
    for k in range(S + 1):
        if k % 5 == 4:
            continue
        for r in itertools.product(range(S - k + 1), repeat=4):
            r4 = S - k - sum(r)
            if r4 < 0:
                continue
            rr = r + (r4,)
            if sum(i * x for i, x in enumerate(rr)) % 5:
                continue
            m = by[k]
            for x in rr:
                m *= by[x]
            tot += m
    lit[S] = tot
print("literal (size-tuples weighted by core counts):", lit)

for S in (4, 9, 14, 19, 29):
    print("S=%d |X|=%d (enum %s) mod5=%d  |X'|=%d mod5=%d" % (
        S, X_gf[S], X_enum[S] if S <= ENUM else "-", X_gf[S] % 5, Xp_gf[S], Xp_gf[S] % 5))
print("S, |X_S| mod 5, |X'_S| mod 5 for S=4 mod 5 up to 100:")
for S in range(4, NMAX + 1, 5):
    print(S, X_gf[S] % 5, Xp_gf[S] % 5, "OK" if X_gf[S] % 5 == Xp_gf[S] % 5 else "DIFF")
