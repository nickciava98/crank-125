# Giro 7 (09/12/2026): estensioni del crank di Andrews-Garvan e del rank alle parole non ordinate.
# Parola w <-> (a; c_1..c_t), a = 1 iniziali, c_i = coda+2 >= 2. Ordinata sse c non decresce.
import sys, itertools
from collections import Counter

def seqs(m):
    if m == 0:
        yield ()
        return
    for c in range(2, m + 1):
        for r in seqs(m - c):
            yield (c,) + r

def words(n):
    for a in range(n + 1):
        for s in SEQ[n - a]:
            yield a, s

def isord(s):
    return all(s[i] <= s[i + 1] for i in range(len(s) - 1))

def des(s):
    return sum(1 for i in range(len(s) - 1) if s[i] > s[i + 1])

def inv(s):
    return sum(1 for i in range(len(s)) for j in range(i + 1, len(s)) if s[i] > s[j])

def maj(s):
    return sum(i + 1 for i in range(len(s) - 1) if s[i] > s[i + 1])

TOP = {'max': lambda s: max(s), 'last': lambda s: s[-1]}
MU = {
    'cnt': lambda a, s: sum(1 for c in s if c > a),
    'suf_first': lambda a, s: next((len(s) - i for i, c in enumerate(s) if c > a), 0),
    'suf_last': lambda a, s: len(s) - max([i + 1 for i, c in enumerate(s) if c <= a], default=0),
}

N = [int(x) for x in sys.argv[1:]] or [9, 14, 19, 24]
SEQ = {}
for m in range(max(N) + 1):
    SEQ[m] = list(seqs(m)) if m < 2 or m > 1 else []
feats = {}
for n in N:
    rows = []
    for a, s in words(n):
        if isord(s):
            continue
        rows.append((a, s, des(s) % 5, inv(s) % 5, maj(s) % 5))
    feats[n] = rows
    print('n', n, '|E|', len(rows), flush=True)

alive = []
for tname, top in TOP.items():
    for mname, mu in MU.items():
        for kind in ('crank', 'rank'):
            base = {}
            for n in N:
                b = []
                for a, s, d, i, m in feats[n]:
                    if kind == 'crank':
                        v = top(s) if a == 0 else mu(a, s) - a
                    else:
                        v = (top(s) if s else 1) - (a + len(s))
                    b.append((v % 5, d, i, m))
                base[n] = Counter(b)
            for e1, e2, e3 in itertools.product(range(5), repeat=3):
                ok = True
                for n in N:
                    cl = [0] * 5
                    for (v, d, i, m), c in base[n].items():
                        cl[(v + e1 * d + e2 * i + e3 * m) % 5] += c
                    if len(set(cl)) > 1:
                        ok = False
                        worst = (n, cl)
                        break
                if ok:
                    alive.append((tname, mname, kind, e1, e2, e3))
                    print('VIVA', tname, mname, kind, e1, e2, e3, flush=True)
    print('fatto', tname, flush=True)
print('vive', len(alive))
