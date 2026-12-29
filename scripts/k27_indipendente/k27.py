import sys
from itertools import combinations_with_replacement, permutations
from collections import Counter


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def beta_set(lam, nbeads):
    lam = list(lam) + [0] * (nbeads - len(lam))
    return [lam[i] + (nbeads - 1 - i) for i in range(nbeads)]


def from_beta(beta):
    b = sorted(beta, reverse=True)
    m = len(b)
    lam = [b[i] - (m - 1 - i) for i in range(m)]
    return tuple(x for x in lam if x > 0)


def core_quotient(lam, t):
    m = len(lam)
    nbeads = ((m // t) + 1) * t
    beta = beta_set(lam, nbeads)
    runners = [[] for _ in range(t)]
    for b in beta:
        runners[b % t].append(b // t)
    core_beta = []
    quot = []
    for r in range(t):
        k = len(runners[r])
        core_beta += [r + t * i for i in range(k)]
        quot.append(from_beta(runners[r]))
    return from_beta(core_beta), quot


def invariants(lam):
    g, _ = core_quotient(lam, 25)
    kappa, q = core_quotient(g, 5)
    s = [sum(x) for x in q]
    for x in q:
        assert core_quotient(x, 5)[0] == x
    assert sum(g) == sum(kappa) + 5 * sum(s)
    return tuple(sorted(v % 5 for v in s)), sum(s) % 25, g


def brute(n):
    fm, fs = Counter(), Counter()
    for lam in partitions(n):
        m, s25, _ = invariants(lam)
        fm[m] += 1
        fs[s25] += 1
    return fm, fs


def brute_cores(N):
    fm = Counter()
    for lam in partitions(N):
        if core_quotient(lam, 25)[0] == lam:
            m, _, _ = invariants(lam)
            fm[m] += 1
    return fm


def series_mul(a, b, D):
    c = [0] * (D + 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j in range(0, min(len(b), D + 1 - i)):
            if b[j]:
                c[i + j] += x * b[j]
    return c


def partition_series(D):
    p = [0] * (D + 1)
    p[0] = 1
    for k in range(1, D + 1):
        for i in range(k, D + 1):
            p[i] += p[i - k]
    return p


def tcore_series(t, D):
    # prod (1-q^{tk})^t / (1-q^k)
    c = partition_series(D)
    for k in range(1, D // t + 1):
        for _ in range(t):
            for i in range(D, t * k - 1, -1):
                c[i] -= c[i - t * k]
    return c


D = 1400
c5 = tcore_series(5, D)
p = partition_series(D)

# p25(w): 25-tuples of partitions
P25 = [1] + [0] * (D // 25)
for _ in range(25):
    P25 = series_mul(P25, p[:D // 25 + 1], D // 25)

SMAX = D // 5
A = [[c5[s] if s % 5 == a else 0 for s in range(SMAX + 1)] for a in range(5)]

MS = list(combinations_with_replacement(range(5), 5))

# For each multiset v: poly in S = sum over ordered residue tuples with multiset v of prod A_{a_r}
Mpoly = {}
for v in MS:
    perms = set(permutations(v))
    prod = [1]
    for a in v:
        prod = series_mul(prod, A[a], SMAX)
    prod = prod + [0] * (SMAX + 1 - len(prod))
    Mpoly[v] = [len(perms) * x for x in prod]
Spoly = [0] * (SMAX + 1)
for v in MS:
    for i, x in enumerate(Mpoly[v]):
        Spoly[i] += x


def core_fibers_M(N):
    out = {}
    for v in MS:
        tot = 0
        for S in range(0, N // 5 + 1):
            if Mpoly[v][S]:
                tot += c5[N - 5 * S] * Mpoly[v][S]
        out[v] = tot
    return out


def core_fibers_S(N):
    out = [0] * 25
    for S in range(0, N // 5 + 1):
        out[S % 25] += c5[N - 5 * S] * Spoly[S]
    return out


def gf_fibers(n):
    fm = {v: 0 for v in MS}
    fs = [0] * 25
    for w in range(0, n // 25 + 1):
        cm = core_fibers_M(n - 25 * w)
        cs = core_fibers_S(n - 25 * w)
        for v in MS:
            fm[v] += P25[w] * cm[v]
        for r in range(25):
            fs[r] += P25[w] * cs[r]
    return fm, fs


def fmt(v):
    return "{" + ",".join(map(str, v)) + "}"


lines = []
log = lines.append

# sanity: 25-core count GF vs our decomposition
c25 = tcore_series(25, D)
for N in range(0, D + 1):
    assert sum(core_fibers_M(N).values()) == c25[N], N
log("Controllo: somma su M delle fibre dei 25-nuclei di N = c_25(N) (serie prod (1-q^25k)^25/(1-q^k)) per N = 0..%d: OK" % D)

BRUTE_MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 30
CORE_BRUTE_MAX = int(sys.argv[2]) if len(sys.argv) > 2 else 40
ok = True
for n in range(0, BRUTE_MAX + 1):
    bm, bs = brute(n)
    gm, gs = gf_fibers(n)
    if any(bm.get(v, 0) != gm[v] for v in MS) or any(bs.get(r, 0) != gs[r] for r in range(25)):
        ok = False
        log("DISCORDANZA n=%d" % n)
log("Validazione enumerazione diretta (abaco) vs funzione generatrice, n = 0..%d, tutte le fibre M e S25: %s" % (BRUTE_MAX, "OK" if ok else "FALLITA"))
ok2 = True
for N in range(0, CORE_BRUTE_MAX + 1):
    bm = brute_cores(N)
    gm = core_fibers_M(N)
    if any(bm.get(v, 0) != gm[v] for v in MS):
        ok2 = False
        log("DISCORDANZA nuclei N=%d" % N)
log("Validazione fibre M sui soli 25-nuclei (enumerazione vs formula), N = 0..%d: %s" % (CORE_BRUTE_MAX, "OK" if ok2 else "FALLITA"))
log("")


def report(n, fm, fs, source):
    log("=== n = %d (%s), p(n) = %d ===" % (n, source, p[n]))
    log("Fibre di M (solo quelle non vuote):")
    for v in MS:
        if fm.get(v, 0):
            log("  M=%s : %d" % (fmt(v), fm[v]))
    log("Fibre di S25 (solo quelle non vuote):")
    for r in range(25):
        if fs[r]:
            log("  S25=%d : %d" % (r, fs[r]))
    sm = sum(fm.get(v, 0) for v in MS)
    ss = sum(fs)
    log("Somma fibre M = %d, somma fibre S25 = %d, p(n) = %d : %s" % (sm, ss, p[n], "OK" if sm == ss == p[n] else "ERRORE"))
    log("Fibre M non multiple di 125: %d ; fibre S25 non multiple di 125: %d" % (
        sum(1 for v in MS if fm.get(v, 0) % 125), sum(1 for r in range(25) if fs[r] % 125)))
    log("")


for n in range(1, 31):
    bm, bs = brute(n)
    report(n, bm, [bs.get(r, 0) for r in range(25)], "enumerazione diretta")

for n in (99, 124, 224, 249, 349, 374):
    gm, gs = gf_fibers(n)
    report(n, gm, gs, "funzione generatrice")

log("=== Punto 3: valori mod 125 ===")
for n in (99, 124):
    gm, gs = gf_fibers(n)
    log("n=%d: M={0,0,0,0,1} -> %d ; M={0,0,0,0,0} -> %d ; S25=0 -> %d ; S25=2 -> %d" % (
        n, gm[(0, 0, 0, 0, 1)] % 125, gm[(0, 0, 0, 0, 0)] % 125, gs[0] % 125, gs[2] % 125))
log("")

log("=== Punto 4: 25-nuclei di N = 125j+124, fibre di M non multiple di 125 ===")
for j in range(11):
    N = 125 * j + 124
    cm = core_fibers_M(N)
    log("j=%d N=%d: c_25(N)=%d, fibre M non vuote=%d, non multiple di 125=%d" % (
        j, N, c25[N], sum(1 for v in MS if cm[v]), sum(1 for v in MS if cm[v] % 125)))

with open(sys.argv[3] if len(sys.argv) > 3 else "USCITA.txt", "w") as f:
    f.write("\n".join(lines) + "\n")
