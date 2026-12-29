"""Riga 16 (a): codici crank125 dell'implementazione ESISTENTE (toolkit/crank125.py, forma semplificata), per il
confronto partizione per partizione con la riscrittura cieca. Codice = 25*g1 + 5*g2 + T.
  old_dump.py enum N OUT.bin [NPROC]   tutte le partizioni di N in ordine lessicografico inverso
  old_dump.py file N IN.txt OUT.bin [NPROC]   una partizione per riga
  old_dump.py sample N COUNT SEED OUT.txt     campione uniforme di partizioni di N (conteggi esatti p(n, ≤m))"""
import os, sys, random
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
TK = os.path.join(HERE, '..', '..', '..', 'toolkit')
sys.path.insert(0, TK)

def revlex(n, m):
    if n == 0:
        yield ()
        return
    for f in range(min(n, m), 0, -1):
        for rest in revlex(n - f, f):
            yield (f,) + rest

_C = None
def _init(n):
    global _C
    import crank125
    _C = crank125.Crank125(n)

def _code(lam):
    (g1, g2), t = _C(lam)
    return 25 * g1 + 5 * g2 + t

def _chunk_first(args):
    n, f = args
    return bytes(_code((f,) + r) for r in revlex(n - f, f))

def _chunk_lines(lines):
    return bytes(_code(tuple(map(int, l.split()))) for l in lines)

def table(n):
    P = [[0] * (n + 1) for _ in range(n + 1)]  # P[k][m] partitions of k with parts <= m
    for m in range(n + 1): P[0][m] = 1
    for k in range(1, n + 1):
        for m in range(1, n + 1):
            P[k][m] = P[k][m - 1] + (P[k - m][m] if m <= k else 0)
    return P

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'enum':
        n, out = int(sys.argv[2]), sys.argv[3]; npr = int(sys.argv[4]) if len(sys.argv) > 4 else 2
        with Pool(npr, _init, (n,)) as pool, open(out, 'wb') as fo:
            for b in pool.imap(_chunk_first, [(n, f) for f in range(n, 0, -1)]): fo.write(b)
    elif mode == 'file':
        n, inp, out = int(sys.argv[2]), sys.argv[3], sys.argv[4]; npr = int(sys.argv[5]) if len(sys.argv) > 5 else 2
        L = open(inp).read().split('\n'); L = [l for l in L if l.strip()]
        ch = [L[i:i + 5000] for i in range(0, len(L), 5000)]
        with Pool(npr, _init, (n,)) as pool, open(out, 'wb') as fo:
            for b in pool.imap(_chunk_lines, ch): fo.write(b)
    elif mode == 'sample':
        n, cnt, seed, out = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
        P = table(n); rng = random.Random(seed)
        with open(out, 'w') as fo:
            for _ in range(cnt):
                k, m, lam = n, n, []
                while k:
                    r = rng.randrange(P[k][m])   # choose largest part f <= m with weight P[k-f][f]
                    f = m
                    while True:
                        w = P[k - f][f] if f <= k else 0
                        if r < w: break
                        r -= w; f -= 1
                    lam.append(f); k -= f; m = f
                fo.write(' '.join(map(str, lam)) + '\n')
