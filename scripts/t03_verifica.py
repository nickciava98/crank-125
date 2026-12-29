# Giro trasferimento (12/12/2026), riga 4: verifica numerica della costruzione generale del Teorema TR
# (ramo-T/note.md §1.3-1.4, Lean Crank/TR): celle a blocchi di periodo z = z(T), completamento s_sigma.
#   esaustiva  T z K sigma : tutte le parole di W_n; per ogni cella T | |C|, validità, s_sigma per chiave,
#                            identità T*(#ord_i + #E_i) = F(n+1), andata e ritorno, classi su E_n.
#   celle      T z K sigma : solo le celle con ordinate (dalle partizioni di n); le altre danno |C|/T per classe.
#   campione   T z K N     : N ordinate a caso, ordinate della cella contate con una DP sui riempimenti, contro |C|/T.
# sigma: rank, crank (Andrews-Garvan), s25 (a08), art (artificiale: 3*#parti + parte massima + #parti distinte).
import hashlib
import random
import sys
from collections import Counter, defaultdict
from functools import lru_cache

from clib import abacus, kappa_vec, lemN_inv_vec, parts

sys.setrecursionlimit(100000)


@lru_cache(None)
def words(s):
    if s == 0:
        return ('',)
    out = tuple('1' + w for w in words(s - 1))
    if s >= 2:
        out += tuple('2' + w for w in words(s - 2))
    return out


@lru_cache(None)
def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def code(w):
    i = w.find('2')
    if i < 0:
        return len(w), []
    return i, [len(x) for x in w[i + 1:].split('2')]


def ordinata(w):
    _, b = code(w)
    return all(b[i] <= b[i + 1] for i in range(len(b) - 1))


def psi(w):
    a, b = code(w)
    return sorted([1] * a + [x + 2 for x in b], reverse=True)


def phi(lam):
    return '1' * lam.count(1) + ''.join('2' + '1' * (x - 2) for x in sorted(x for x in lam if x >= 2))


def rank(lam):
    return lam[0] - len(lam) if lam else 0


def crank(lam):
    om = lam.count(1)
    if om == 0:
        return max(lam) if lam else 0
    return sum(1 for x in lam if x > om) - om


def s25(lam):
    c, Q = abacus(list(lam))
    k1 = kappa_vec(c)
    q = sum(sum(x) for x in Q)
    e2 = sum(i * sum(Q[i]) for i in range(5)) % 5 if q % 5 else kappa_vec(lemN_inv_vec(c))
    return 5 * k1 + e2


def art(lam):
    return 3 * len(lam) + (lam[0] if lam else 0) + len(set(lam))


SIG = {'rank': rank, 'crank': crank, 's25': s25, 'art': art}


def pieces(w, z, K):
    cuts = {0}
    s = 0
    for ch in w:
        s += int(ch)
        cuts.add(s)
    F = [j for j in range(K + 1) if z * j in cuts and z * j + z - 1 in cuts]
    L, R = F[0], F[-1]
    iv = [(z * j, z * j + z - 1) for j in sorted({L, R})]
    if L == R:
        if L >= 1:
            iv.append((z * (L - 1), z * (L - 1) + z - 2))
        for d in (1, 2):
            if L + d <= K:
                iv.append((z * (L + d) + 1, z * (L + d) + z - 1))
    iv.sort()
    for a, b in iv:
        assert a in cuts and b in cuts, (w, a, b)
    return iv, (L, R)


def split(w, iv):
    starts = dict(iv)
    ctx, key = [], []
    s, i = 0, 0
    while i < len(w):
        if s in starts:
            e = starts[s]
            st = i
            while s < e:
                s += int(w[i])
                i += 1
            key.append(w[st:i])
            ctx.append('#')
        else:
            ctx.append(w[i])
            s += int(w[i])
            i += 1
    return ''.join(ctx) + str(iv), key


def csize(iv):
    r = 1
    for a, b in iv:
        r *= fib(b - a + 1)
    return r


@lru_cache(None)
def index_of(s):
    return {w: i for i, w in enumerate(words(s))}


def esaustiva(T, z, K, sig):
    n = z * K + z - 1
    cells = defaultdict(list)
    for w in words(n):
        iv, _ = pieces(w, z, K)
        ctx, key = split(w, iv)
        idx = tuple(index_of(len_sum(f))[f] for f in key)
        cells[ctx].append((idx, w, iv))
    oc, ec, h = Counter(), Counter(), hashlib.sha256()
    worst, bad_div, bad_valid, bad_rt = 0.0, 0, 0, 0
    tot = 0
    for ctx in sorted(cells):
        C = cells[ctx]
        tot += len(C)
        assert len(C) == csize(C[0][2])
        if len(C) % T:
            bad_div += 1
            continue
        m = len(C) // T
        vals = Counter()
        no = []
        for idx, w, _ in C:
            if ordinata(w):
                v = SIG[sig](psi(w)) % T
                vals[v] += 1
                oc[v] += 1
            else:
                no.append((idx, w))
        nord = sum(vals.values())
        worst = max(worst, nord / m)
        if any(vals[i] > m for i in range(T)):
            bad_valid += 1
            continue
        comp = [i for i in range(T) for _ in range(m - vals[i])]
        no.sort()
        assert len(comp) == len(no)
        back = Counter()
        sv = {}
        for (idx, w), v in zip(no, comp):
            ec[v] += 1
            sv[w] = v
            h.update(f'{w}:{v};'.encode())
        # ritorno: completamento di s sulle ordinate, per chiave
        cnt = Counter(sv.values())
        comp2 = [i for i in range(T) for _ in range(m - cnt[i])]
        if Counter(comp2) != vals:
            bad_rt += 1
    assert tot == fib(n + 1)
    ident = all(T * (oc[i] + ec[i]) == fib(n + 1) for i in range(T))
    E = sum(ec.values())
    eq = len(set(ec[i] for i in range(T))) == 1
    print(f'[esaustiva] T={T} z={z} K={K} n={n} sigma={sig} celle={len(cells)} |W|=F({n + 1})={fib(n + 1)} '
          f'T|C| sempre={bad_div == 0} celle non valide={bad_valid} peggiore nOrd/m={worst:.4f} '
          f'identità={ident} ritorno={bad_rt == 0}')
    print(f'    ordinate per classe={[oc[i] for i in range(T)]}')
    print(f'    E_n per classe={[ec[i] for i in range(T)]} |E|={E} uguali={eq} sha256={h.hexdigest()[:16]}')
    return ident and bad_div == 0 and bad_rt == 0


def len_sum(f):
    return sum(int(c) for c in f)


def celle(T, z, K, sig):
    n = z * K + z - 1
    cells = {}
    oc = Counter()
    for lam in parts(n):
        lam = list(lam)
        w = phi(lam)
        assert ordinata(w)
        iv, _ = pieces(w, z, K)
        ctx, _ = split(w, iv)
        v = SIG[sig](lam) % T
        oc[v] += 1
        if ctx not in cells:
            cells[ctx] = [csize(iv), Counter()]
        cells[ctx][1][v] += 1
    F = fib(n + 1)
    S = sum(c[0] for c in cells.values())
    assert (F - S) % T == 0
    ec = Counter({i: (F - S) // T for i in range(T)})
    bad_div, bad_valid, worst = 0, 0, 0.0
    for size, vals in cells.values():
        if size % T:
            bad_div += 1
            continue
        m = size // T
        worst = max(worst, sum(vals.values()) / m)
        for i in range(T):
            if vals[i] > m:
                bad_valid += 1
            ec[i] += m - vals[i]
    ident = all(T * (oc[i] + ec[i]) == F for i in range(T))
    p = sum(oc.values())
    equi_o = len(set(oc[i] for i in range(T))) == 1
    equi_e = len(set(ec[i] for i in range(T))) == 1
    print(f'[celle] T={T} z={z} K={K} n={n} sigma={sig} p(n)={p} T|p(n)={p % T == 0} celle con ordinate={len(cells)} '
          f'T|C| sempre={bad_div == 0} celle non valide={bad_valid} peggiore nOrd/m={worst:.4f} identità={ident}')
    print(f'    sigma equidistribuita sulle ordinate={equi_o}; classi di s su E_n: min={min(ec.values())} '
          f'max={max(ec.values())} uguali={equi_e}')
    return ident and bad_div == 0 and bad_valid == 0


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


def fill(states, s):
    dp = [states]
    for k in range(1, s + 1):
        new = defaultdict(int)
        for key, c in step(dp[k - 1], '1').items():
            new[key] += c
        if k >= 2:
            for key, c in step(dp[k - 2], '2').items():
                new[key] += c
        dp.append(new)
    return dp[s]


def ord_in_cell(w, iv):
    states = {(False, -1, 0): 1}
    pos, i = 0, 0
    for a, b in iv:
        while pos < a:
            states = step(states, w[i])
            pos += int(w[i])
            i += 1
        while pos < b:
            pos += int(w[i])
            i += 1
        states = fill(states, b - a)
    while i < len(w):
        states = step(states, w[i])
        i += 1
    return sum(c for (seen, last, op), c in states.items() if not seen or op >= last)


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


def table(n):
    p = [[0] * (n + 1) for _ in range(n + 1)]
    for m in range(n + 1):
        p[0][m] = 1
    for k in range(1, n + 1):
        for m in range(1, n + 1):
            p[k][m] = p[k][m - 1] + (p[k - m][m] if m <= k else 0)
    return p


def campione(T, z, K, N):
    n = z * K + z - 1
    random.seed(20261212 + T)
    p = table(n)
    fams = {'uniformi': lambda: sample(n, n, p),
            'molti_1': lambda: [1] * (a := random.randint(n // 2, n - 2)) + sample(n - a, n - a, p),
            'parti_grandi': lambda: sample(n, n, p) if random.random() < 0.5 else [n]}
    worst, over, bad_div, kinds = 0.0, 0, 0, Counter()
    for name, gen in fams.items():
        for _ in range(N):
            lam = sorted(gen(), reverse=True)
            w = phi(lam)
            iv, (L, R) = pieces(w, z, K)
            size = csize(iv)
            if size % T:
                bad_div += 1
                continue
            o = ord_in_cell(w, iv)
            assert o >= 1
            worst = max(worst, o * T / size)
            over += o * T > size
            kinds['1b' if L == R else '2b'] += 1
    print(f'[campione] T={T} z={z} K={K} n={n} campioni={3 * N} T|C| sempre={bad_div == 0} '
          f'celle oltre |C|/T={over} peggiore nOrd*T/|C|={worst:.3e} tipi={dict(kinds)}')
    return over == 0 and bad_div == 0


if __name__ == '__main__':
    mode = sys.argv[1]
    T, z, K = map(int, sys.argv[2:5])
    if mode == 'esaustiva':
        ok = esaustiva(T, z, K, sys.argv[5])
    elif mode == 'celle':
        ok = celle(T, z, K, sys.argv[5])
    else:
        ok = campione(T, z, K, int(sys.argv[5]))
    print('ESITO', 'ok' if ok else 'FALLITO')
