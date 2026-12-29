# Giro approfondimento (09/12/2026), punto 1: la statistica s_t del Teorema CA (t = 7, 11) su tutte le parole di W_n,
# dalle definizioni di a05_DEFINIZIONI_CA.md. Classi, massimo ordinate/m, impronta sha256 come in c03.
# Uso: a05_ca.py t n1,n2,...
import hashlib
import sys
from collections import Counter, defaultdict
from itertools import product

Z = {7: 8, 11: 10}


def words(s):
    if s == 0:
        return ['']
    out = ['1' + w for w in words(s - 1)]
    if s >= 2:
        out += ['2' + w for w in words(s - 2)]
    return out


def code(w):
    i = w.find('2')
    if i < 0:
        return len(w), []
    return i, [len(x) for x in w[i + 1:].split('2')]


def ordinata(w):
    _, b = code(w)
    return all(b[i] <= b[i + 1] for i in range(len(b) - 1))


def crank_w(w):
    a, b = code(w)
    lam = [1] * a + [x + 2 for x in b]
    om = a
    if om == 0:
        return max(lam)
    return sum(1 for x in lam if x > om) - om


def pezzi(w, n, z):
    K = (n - (z - 1)) // z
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
    return iv


def spezza(w, iv):
    """restituisce (contesto, chiave): contesto con '#', chiave = sottoparole dei pezzi"""
    starts = dict(iv)
    out, key = [], []
    s, i = 0, 0
    while i < len(w):
        if s in starts:
            e = starts[s]
            st = i
            while s < e:
                s += int(w[i])
                i += 1
            key.append(w[st:i])
            out.append('#')
        else:
            out.append(w[i])
            s += int(w[i])
            i += 1
    return ''.join(out), tuple(key)


def calcola(t, n):
    z = Z[t]
    W = words(n)
    cells = defaultdict(list)
    for w in W:
        iv = pezzi(w, n, z)
        ctx, key = spezza(w, iv)
        cells[(ctx, tuple(b - a for a, b in iv))].append((key, w))
    s = {}
    worst = 0
    over = 0
    tot = 0
    for (ctx, lens), mem in cells.items():
        size = 1
        for ln in lens:
            size *= len(words(ln))
        assert size == len(mem), (ctx, size, len(mem))
        tot += size
        m = size // t
        ordn = [w for _, w in mem if ordinata(w)]
        worst = max(worst, len(ordn) / m)
        over += len(ordn) > m
        V = Counter(crank_w(w) % t for w in ordn)
        comp = []
        for r in range(t):
            comp += [r] * (m - V[r])
        non = sorted((k, w) for k, w in mem if not ordinata(w))
        assert len(non) == len(comp)
        for (k, w), v in zip(non, comp):
            s[w] = v
    assert tot == len(W)
    cls = Counter(s.values())
    h = hashlib.sha256()
    for w in sorted(W):
        if w in s:
            h.update(('%s %d\n' % (w, s[w])).encode())
    return len(cells), worst, over, [cls[i] for i in range(t)], h.hexdigest()


if __name__ == '__main__':
    t = int(sys.argv[1])
    for n in [int(x) for x in sys.argv[2].split(',')]:
        nc, worst, over, cls, hx = calcola(t, n)
        print(f't={t} n={n} celle={nc} max_ordinate/m={worst:.4f} celle_oltre_m={over} classi={cls} sha256={hx}',
              flush=True)
