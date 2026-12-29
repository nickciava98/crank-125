# Giro approfondimento, RN-001 di adversarial review: ordinate per cella su celle reali a K grande (t = 7, 11), senza i modelli
# di a04. Le ordinate di una cella si contano esattamente con una programmazione dinamica sulle code.
# Partizioni campionate (seme fisso): uniformi, a parti <= 2z, con al più 8 parti, con molti 1.
# Uso: a10_grandiK.py t K campioni
import random
import sys
from collections import Counter, defaultdict

T = int(sys.argv[1])
Z = {7: 8, 11: 10}[T]
K = int(sys.argv[2])
NS = int(sys.argv[3])
N = Z * K + Z - 1
random.seed(20261209 + T)


def words(s):
    if s == 0:
        return ['']
    return ['1' + w for w in words(s - 1)] + (['2' + w for w in words(s - 2)] if s >= 2 else [])


FILL = {s: words(s) for s in (Z - 2, Z - 1)}


def table(n, mx):
    p = [[0] * (mx + 1) for _ in range(n + 1)]
    for m in range(mx + 1):
        p[0][m] = 1
    for k in range(1, n + 1):
        for m in range(1, mx + 1):
            p[k][m] = p[k][m - 1] + (p[k - m][m] if m <= k else 0)
    return p


def sample(n, mx, p):
    lam = []
    while n:
        r = random.randrange(p[n][min(mx, n)])
        m = min(mx, n)
        while r >= p[n][m] - p[n][m - 1]:
            r -= p[n][m] - p[n][m - 1]
            m -= 1
        lam.append(m)
        n -= m
        mx = m
    return lam


def sample_parts(n, k):
    cuts = sorted(random.sample(range(1, n), k - 1))
    return sorted([b - a for a, b in zip([0] + cuts, cuts + [n])], reverse=True)


def phi(lam):
    return '1' * lam.count(1) + ''.join('2' + '1' * (x - 2) for x in sorted(x for x in lam if x >= 2))


def pieces(w):
    cuts = {0}
    s = 0
    for ch in w:
        s += int(ch)
        cuts.add(s)
    F = [j for j in range(K + 1) if Z * j in cuts and Z * j + Z - 1 in cuts]
    L, R = F[0], F[-1]
    pc = [(Z * L, Z * L + Z - 1)]
    if R != L:
        pc.append((Z * R, Z * R + Z - 1))
    else:
        if L >= 1:
            pc.append((Z * (L - 1), Z * (L - 1) + Z - 2))
        for d in (1, 2):
            if L + d <= K:
                pc.append((Z * (L + d) + 1, Z * (L + d) + Z - 1))
    pc.sort()
    for a, b in pc:
        assert a in cuts and b in cuts
    return pc, (L, R)


def step(states, ch):
    out = defaultdict(int)
    for (seen, last, op), c in states.items():
        if ch == '1':
            out[(seen, last, op + 1 if seen else 0)] += c
        elif not seen:
            out[(True, -1, 0)] += c
        elif op >= last:
            out[(True, op, 0)] += c
    return out


def ordered_in_cell(w, pc):
    states = {(False, -1, 0): 1}
    pos = 0
    i = 0
    for a, b in pc:
        while pos < a:
            states = step(states, w[i])
            pos += int(w[i])
            i += 1
        while pos < b:
            pos += int(w[i])
            i += 1
        new = defaultdict(int)
        for f in FILL[b - a]:
            st = states
            for ch in f:
                st = step(st, ch)
            for k, v in st.items():
                new[k] += v
        states = new
    while i < len(w):
        states = step(states, w[i])
        i += 1
    return sum(c for (seen, last, op), c in states.items() if not seen or op >= last)


def size(pc):
    r = 1
    for a, b in pc:
        r *= len(FILL[b - a])
    return r


p_all = table(N, N)
p_small = table(N, 2 * Z)
fam = {'uniformi': lambda: sample(N, N, p_all), 'parti<=2z': lambda: sample(N, 2 * Z, p_small),
       'al_piu_8_parti': lambda: sample_parts(N, random.randint(1, 8)),
       'molti_1': lambda: [1] * (a := random.randint(N // 2, N - 2)) + sample(N - a, N - a, p_all)}
def mirata():
    while True:
        a = random.randint(0, 3 * Z)
        S = random.sample(range(2, 2 * Z + 1), random.randint(1, 3))
        rest, lam = N - a, [1] * a
        while rest > 0:
            x = random.choice(S)
            if x > rest:
                x = rest if rest >= 2 else None
            if x is None:
                break
            lam.append(x)
            rest -= x
        if rest == 0:
            lam = sorted(lam, reverse=True)
            pc, LR = pieces(phi(lam))
            if LR[0] == LR[1]:
                return lam


fam['mirate_L=R'] = mirata
print(f't={T} z={Z} K={K} n={N} campioni per famiglia={NS}')
tot = Counter()
for name, gen in fam.items():
    worst, over, kinds, seen = 0.0, 0, Counter(), set()
    for _ in range(NS):
        lam = sorted(gen(), reverse=True)
        w = phi(lam)
        pc, LR = pieces(w)
        key = (w[:0], tuple(pc))
        o = ordered_in_cell(w, pc)
        m = size(pc) // T
        assert o >= 1
        lc = 'L0' if LR[0] == 0 else 'L1' if LR[0] == 1 else 'L2+'
        rc = {0: 'RK', 1: 'RK-1', 2: 'RK-2'}.get(K - LR[1], 'R<K-2')
        kinds[('1b' if LR[0] == LR[1] else '2b', lc, rc)] += 1
        worst = max(worst, o / m)
        over += o > m
    print(f'  {name}: peggiore ordinate/m = {worst:.4f}, celle oltre m = {over}')
    print('    contesti', ' '.join(f'{"/".join(k)}:{v}' for k, v in sorted(kinds.items())))
    tot['over'] += over
print('ESITO', 'nessuna cella oltre m' if tot['over'] == 0 else 'CELLE OLTRE m')
