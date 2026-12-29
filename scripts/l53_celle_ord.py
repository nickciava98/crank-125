# Giro 7 (09/12/2026): celle minmax a partire dalle sole ordinate (veloce). Per ogni lambda |- n: w = Phi(lambda),
# G = {min F(w), max F(w)}, cella = 5^|G| riempimenti di G; S = ordinate nella cella. Conta le celle per (|G|, |S|) e
# le celle in cui una statistica r (crank, rank, kappa GKS) supera la molteplicita' m = |cella|/5.
import sys
from collections import Counter
from itertools import product
from multiprocessing import Pool
sys.path.insert(0, '.')
from l50_blocchi import free_blocks, refill, ordered, lam_of, pstats
from clib import parts, iota


def run(n):
    seen = set()
    typ = Counter()
    bad = Counter()
    ex = {}
    for lam in parts(n):
        w = iota(lam)
        F = free_blocks(w, n)
        G = tuple(sorted({F[0], F[-1]}))
        key = (refill(w, n, {j: 0 for j in G}), G)
        if key in seen:
            continue
        seen.add(key)
        ws = [refill(w, n, dict(zip(G, f))) for f in product(range(5), repeat=len(G))]
        S = [x for x in ws if ordered(x)]
        m = len(ws) // 5
        typ[(len(G), len(S))] += 1
        if len(S) > m:
            R = [pstats(lam_of(x)) for x in S]
            for ri, nm in enumerate(['crank', 'rank', 'kappa']):
                c = Counter(r[ri] % 5 for r in R)
                if max(c.values()) > m:
                    bad[nm] += 1
                    ex.setdefault(nm, key)
    return n, len(seen), sorted(typ.items()), dict(bad), ex


if __name__ == '__main__':
    N = [int(x) for x in sys.argv[2:]]
    with Pool(int(sys.argv[1])) as P:
        for n, nc, typ, bad, ex in P.imap(run, N):
            print('n', n, 'celle con ordinate', nc, 'cattive', bad, flush=True)
            print('   tipi', typ, flush=True)
            print('   esempi', ex, flush=True)
