# Punto 2 (RF'): due controlli in un secondo modo.
# 1) K su Phi(P_n) ha classi uguali per n = 5k+4 <= NP: programmazione dinamica sulle partizioni lette come Phi(lambda)
#    rovesciata (parti in ordine decrescente, poi gli 1), con stato (indice mod 5, acc mod 5); i valori di K vengono dalla
#    formula di GKS Teorema 3 (p5(x) = (x-2)^2, correzione -sum p5(i-1)), scritta qui da capo, non dall'automa.
# 2) l'automa quoziente di a13 decide la validita' della cella come la definizione (a11) su tutte le parole, n <= NV.
import sys
from functools import lru_cache
sys.setrecursionlimit(100000)
sys.path.insert(0, '.')
NP = int(sys.argv[1]); NV = int(sys.argv[2])


def p5(x):
    return ((x - 2) ** 2) % 5


def gks_counts(n):
    # f(rest, maxpart, i mod 5) = vettore dei conteggi di sum_{j>i} p5(l_j - j) - p5(j-1) mod 5, parti <= maxpart
    @lru_cache(maxsize=None)
    def f(rest, mx, i):
        out = [0] * 5
        if rest == 0:
            out[0] = 1
            return tuple(out)
        for part in range(min(rest, mx), 0, -1):
            j = i + 1
            d = (p5(part - j) - p5(j - 1)) % 5
            sub = f(rest - part, part, j % 5)
            for r in range(5):
                out[(r + d) % 5] += sub[r]
        return tuple(out)
    return f(n, n, 0)


if __name__ == '__main__':
    import l26_feat
    from l33_krev import K
    from clib import parts
    for n in range(9, 30, 5):
        direct = [0] * 5
        for lam in parts(n):
            w = '1' * lam.count(1) + ''.join('2' + '1' * (p - 2) for p in sorted(x for x in lam if x >= 2))
            g = sum(p5(p - i) - p5(i - 1) for i, p in enumerate(lam, 1)) % 5
            assert K(w) == g, (lam, K(w), g)
            direct[g] += 1
        assert tuple(direct) == gks_counts(n), (n, direct, gks_counts(n))
    print('K(Phi(lambda)) = crank GKS Teorema 3 su ogni partizione di n = 9..29, e conteggi = programmazione dinamica: OK', flush=True)
    for n in range(4, NP + 1, 5):
        c = gks_counts(n)
        assert len(set(c)) == 1, (n, c)
    print('crank GKS (Teorema 3) con classi uguali su P_n, n = 4, 9, ..., %d: OK' % (NP - (NP - 4) % 5), flush=True)
    sys.argv = ['x', '4', '19']
    import a13_certificato_rfp as C
    from a11_rfp_celle import free, refill, inlam, FILLS
    from collections import Counter
    for n in range(9, NV + 1, 5):
        k = (n - 4) // 5
        bad = 0
        for w in l26_feat.comps(n):
            st = (0, 0, None, 0, ((0, 0, 0), (None, 0, False)), None)
            for c in reversed(w):
                st = C.step(st, c)
            F = free(w, k)
            G = sorted({F[0], F[-1]})
            mem = [w]
            for j in G:
                mem = [refill(v, j, f) for v in mem for f in FILLS]
            cnt = Counter(K(v) for v in mem if inlam(v, 4))
            vd = all(x <= len(mem) // 5 for x in cnt.values())
            bad += (vd != C.valid(st))
        print('n', n, 'validita\' automa quoziente vs definizione: discordanze', bad, flush=True)
