# Punto 1 (lunghezze esatte): testimoni del Teorema E (forme a blocchi graduate) sul residuo mod 125.
# Per ogni raggruppamento pi dei sei nuclei (mu, d0..d4) in >= 2 blocchi, il blocco b con k nuclei e totale S ha
# a5^{*k}(S) valori; la forma chiede sum_b v5(a5^{*k_b}(S_b)) + 1 >= 3. Un testimone x (vettore delle sei taglie
# nella classe) con sum_b v5 <= 1 per TUTTI i 202 raggruppamenti esclude la classe.
# a5 da due metodi: serie E(q^5)^5/E(q) e conteggio sul reticolo (l02).
import itertools
import sys
from collections import Counter

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 499


def series_mul(a, b, n):
    c = [0] * (n + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(0, n + 1 - i):
                c[i + j] += x * b[j]
    return c


def euler(n, step=1):
    # E(q^step) = prod (1 - q^{step k}), via pentagonal numbers
    e = [0] * (n + 1)
    k = 0
    while True:
        done = True
        for kk in ((k,), (k, -k))[k > 0]:
            g = kk * (3 * kk - 1) // 2 * step
            if g <= n:
                e[g] += (-1) ** (kk % 2)
                done = False
        if done and k > 0:
            break
        k += 1
    return e


def inv_series(a, n):
    b = [0] * (n + 1)
    b[0] = 1
    for m in range(1, n + 1):
        b[m] = -sum(a[i] * b[m - i] for i in range(1, m + 1))
    return b


E1 = euler(NMAX)
E5 = euler(NMAX, 5)
P = inv_series(E1, NMAX)
E5p = [1] + [0] * NMAX
for _ in range(5):
    E5p = series_mul(E5p, E5, NMAX)
a5 = series_mul(E5p, P, NMAX)

# secondo metodo (reticolo GKS), fino a 199
from fractions import Fraction as Fr
cnt = Counter()
R = 10
for c in itertools.product(range(-R, R + 1), repeat=4):
    c = list(c) + [-sum(c)]
    s = Fr(5, 2) * sum(x * x for x in c) + sum(i * x for i, x in enumerate(c))
    if s <= 199:
        cnt[int(s)] += 1
assert all(cnt[s] == a5[s] for s in range(200)), 'a5: i due metodi non coincidono'
if __name__ == '__main__':
    print('a5 controllato con il reticolo fino a 199; a5(0..9) =', a5[:10])

conv = {1: a5}
for k in range(2, 7):
    conv[k] = series_mul(conv[k - 1], a5, NMAX)
# secondo metodo per le convoluzioni: a5^{*k} = coefficienti di E(q^5)^{5k} / E(q)^k
for k in range(2, 7):
    num = [1] + [0] * NMAX
    for _ in range(5 * k):
        num = series_mul(num, E5, NMAX)
    den = [1] + [0] * NMAX
    for _ in range(k):
        den = series_mul(den, P, NMAX)
    assert series_mul(num, den, NMAX) == conv[k], 'convoluzione %d' % k


def v5(x):
    assert x > 0
    v = 0
    while x % 5 == 0:
        x //= 5
        v += 1
    return v


def set_partitions(s):
    if not s:
        yield []
        return
    first, rest = s[0], s[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


GROUPINGS = [p for p in set_partitions(list(range(6))) if len(p) >= 2]
assert len(GROUPINGS) == 202
V5K = {k: [v5(x) for x in conv[k]] for k in conv}

classes = []
for good in range(3):
    for bad in itertools.product((0, 1), repeat=2):
        p = [None] * 3
        bi = [k for k in range(3) if k != good]
        p[bi[0]], p[bi[1]] = bad
        p[good] = (4 - sum(bad)) % 5
        classes.append(tuple(p))
assert len(classes) == 12


MASKS = list(range(1, 64))
GMASKS = [[sum(1 << i for i in b) for b in g] for g in GROUPINGS]


def worst(x):
    # massimo su tutti i raggruppamenti di sum_b v5(a5^{*k_b}(S_b))
    vm = [0] * 64
    for m in MASKS:
        idx = [i for i in range(6) if m >> i & 1]
        vm[m] = V5K[len(idx)][sum(x[i] for i in idx)]
    best = 0
    for gm in GMASKS:
        t = 0
        for m in gm:
            t += vm[m]
        if t > best:
            best = t
            if best > 1:
                return best
    return best


def cls(x):
    return tuple((x[2 * k] + x[2 * k + 1]) % 5 for k in range(3))


def compositions(N, k):
    if k == 1:
        yield (N,)
        return
    for a in range(N + 1):
        for r in compositions(N - a, k - 1):
            yield (a,) + r


RES = list(itertools.product(range(5), repeat=6))
CLS = set(classes)


def level_in(x, g, dom):
    # True se ogni x' con gli stessi totali di blocco ha la classe in dom (conto esatto sui residui: x' con residui r
    # esiste se e solo se in ogni blocco sum r_i <= S_b e sum r_i = S_b mod 5)
    tots = [sum(x[i] for i in b) for b in g]
    for r in RES:
        ok = True
        for b, t in zip(g, tots):
            sr = sum(r[i] for i in b)
            if sr > t or (t - sr) % 5:
                ok = False
                break
        if ok and cls(r) not in dom:
            return False
    return True


def sums_v(x):
    vm = [0] * 64
    for m in MASKS:
        idx = [i for i in range(6) if m >> i & 1]
        vm[m] = V5K[len(idx)][sum(x[i] for i in idx)]
    return [sum(vm[m] for m in gm) for gm in GMASKS]


def universal(x):
    return max(sums_v(x)) <= 1


def robust(x, dom):
    # ogni raggruppamento con sum v5 >= 2 ha un insieme di livello che esce dal dominio
    return all(t <= 1 or not level_in(x, g, dom) for t, g in zip(sums_v(x), GROUPINGS))


def candidates(N, p):
    # prima i vettori con le taglie vicine a N/6, poi allargando la banda
    base = N // 6
    seen = set()
    for w in range(0, N + 1):
        lo, hi = max(0, base - w), base + w
        for x in itertools.product(range(lo, hi + 1), repeat=5):
            s = N - sum(x)
            if s < lo or s > hi:
                continue
            y = x + (s,)
            if y in seen or cls(y) != p:
                continue
            seen.add(y)
            yield y
        if hi >= N:
            break


def witness(p, N, kind):
    dom = CLS if kind == 'residuo' else {p}
    for x in candidates(N, p):
        if universal(x):
            return x, 'universale'
        if robust(x, dom):
            return x, 'robusto per ' + kind
    return None, None


def job(args):
    p, N = args
    x, how = witness(p, N, 'residuo')
    return p, N, x, how


if __name__ == '__main__':
    import multiprocessing as mp
    Ns = [int(a) for a in sys.argv[2].split(',')] if len(sys.argv) > 2 else [24, 49, 74, 99, 124]
    cpus = __import__('os').cpu_count()
    with mp.Pool(cpus) as pool:
        res = pool.map(job, [(p, N) for N in Ns for p in classes])
    allok = True
    for p, N, x, how in res:
        if x is None:
            allok = False
            print('N =', N, 'classe', p, 'NESSUN testimone')
            continue
        assert cls(x) == p and sum(x) == N
        assert universal(x) or robust(x, CLS)
        print('N =', N, 'classe', p, 'testimone', x, how)
    print('v5(a5^{*6}(N)):', [(N, v5(conv[6][N])) for N in Ns])
    print('TUTTO OK' if allok else 'ESITO NEGATIVO')
