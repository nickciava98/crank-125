# Giro approfondimento (09/12/2026), punto 1: celle allargate. Oltre ai blocchi liberi G = {L, R} si rifanno anche
# segmenti rigidi (i tratti di z-2 celle fra due domino del prefisso P e del suffisso Q): rifarli non cambia i tagli
# alle posizioni = 0, z-1 mod z, quindi non cambia F(w). Misura, per ogni cella che contiene parole ordinate, il numero
# di ordinate e m = |cella| / t, e i residui di rank, crank, crank della coniugata.
# Disegno: SEG = insieme di etichette fra 'gL' (segmento prima di L), 'h1' (dopo R), 'g1' (primo), 'hm' (ultimo);
# SOLO_U = 1 per allargare solo le celle a un blocco. Uso: a03_celle_larghe.py t n1,n2 SEG SOLO_U [processi]
import sys
from collections import defaultdict, Counter
from multiprocessing import Pool

Z = {5: 5, 7: 8, 11: 10}
DEPTH = [1, 1]


def ncomp(s):
    a, b = 1, 1
    for _ in range(s):
        a, b = b, a + b
    return a


def parts(n, m=None):
    if m is None:
        m = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for r in parts(n - k, k):
            yield (k,) + r


def word(lam):
    a = lam.count(1)
    big = sorted(x for x in lam if x >= 2)
    return '1' * a + ''.join('2' + '1' * (x - 2) for x in big)


def rank(lam):
    return lam[0] - len(lam)


def crank(lam):
    w = lam.count(1)
    if w == 0:
        return lam[0]
    return sum(1 for x in lam if x > w) - w


def conj(lam):
    return tuple(sum(1 for x in lam if x > i) for i in range(lam[0]))


def cella(w, n, z, seg, solo_u):
    K = (n - (z - 1)) // z
    cuts = {0}
    s = 0
    for ch in w:
        s += int(ch)
        cuts.add(s)
    F = [j for j in range(K + 1) if z * j in cuts and z * j + z - 1 in cuts]
    L, R = F[0], F[-1]
    G = sorted({L, R})
    iv = [(z * j, z * j + z - 1) for j in G]   # intervalli di celle (inizio escluso, fine inclusa)
    if not (solo_u and L != R):
        for d in range(1, DEPTH[0] + 1):
            if L - d >= 0:
                iv.append((z * (L - d), z * (L - d) + z - 2))
        for d in range(1, DEPTH[1] + 1):
            if R + d <= K:
                iv.append((z * (R + d) + 1, z * (R + d) + z - 1))
    iv = sorted(set(iv))
    out, key = '', []
    s, i = 0, 0
    starts = {a: b for a, b in iv}
    size = 1
    while i < len(w):
        if s in starts:
            e = starts[s]
            st = i
            while s < e:
                s += int(w[i])
                i += 1
            assert s == e, (w, s, e)
            key.append(w[st:i])
            out += '#'
            size *= ncomp(e - starts_inv(iv, e))
        else:
            out += w[i]
            s += int(w[i])
            i += 1
    return out, tuple(key), size


def starts_inv(iv, e):
    for a, b in iv:
        if b == e:
            return a
    raise KeyError


def lavoro(args):
    t, n, lams, seg, solo_u = args
    DEPTH[:] = list(seg)
    z = Z[t]
    res = []
    for lam in lams:
        cw, key, size = cella(word(lam), n, z, seg, solo_u)
        res.append((cw, size, rank(lam) % t, crank(lam) % t, crank(conj(lam)) % t))
    return res


if __name__ == '__main__':
    t = int(sys.argv[1])
    ns = [int(x) for x in sys.argv[2].split(',')]
    DEPTH[:] = [int(x) for x in sys.argv[3].split(',')]
    seg = tuple(DEPTH)
    solo_u = int(sys.argv[4])
    npr = int(sys.argv[5]) if len(sys.argv) > 5 else 8
    for n in ns:
        L = list(parts(n))
        ch = [(t, n, L[i::npr * 4], tuple(DEPTH), solo_u) for i in range(npr * 4)]
        with Pool(npr) as P:
            R = [x for r in P.map(lavoro, ch) for x in r]
        cells = defaultdict(list)
        size = {}
        for cw, sz, *st in R:
            cells[cw].append(st)
            size[cw] = sz
        worst = max(cells, key=lambda c: len(cells[c]) * t / size[c])
        over = [c for c in cells if len(cells[c]) > size[c] // t]
        bad = [0, 0, 0]
        for c, L2 in cells.items():
            m = size[c] // t
            for k in range(3):
                if max(Counter(x[k] for x in L2).values()) > m:
                    bad[k] += 1
        print(f't={t} n={n} depth={DEPTH} solo_u={solo_u} celle={len(cells)} ordinate>m: {len(over)} '
              f'peggiore {len(cells[worst])}/{size[worst] // t} non valide rank/crank/coniug={bad}', flush=True)
        for c in sorted(over, key=lambda c: -len(cells[c]) * t / size[c])[:6]:
            print('    ', c, len(cells[c]), size[c] // t)
