# Giro 7 (09/12/2026): blocchi liberi. B_j = celle 5j+1..5j+4 (j = 0..k, n = 5k+4) e' libero se w si taglia dopo
# 5j e dopo 5j+4. I riempimenti di un blocco libero si cambiano senza toccare gli altri blocchi liberi: (Z/5)^F(w) agisce.
# Celle di prova: orbita del sottogruppo generato da due blocchi scelti (min F, max F) o (min F, secondo di F).
# Condizione di separazione per una cella di 5m parole: ogni valore di r compare al piu' m volte fra le ordinate.
import sys
from collections import Counter, defaultdict
sys.path.insert(0, '.')
from l26_feat import comps, pstats

W4 = ['1111', '112', '121', '211', '22']
IDX = {f: i for i, f in enumerate(W4)}


def cuts(w):
    E = {0}
    p = 0
    for ch in w:
        p += int(ch)
        E.add(p)
    return E


def free_blocks(w, n):
    E = cuts(w)
    return [j for j in range((n - 4) // 5 + 1) if 5 * j in E and 5 * j + 4 in E]


def cellsplit(w):
    """lista di segmenti: le parti rigide e i blocchi (j, riempimento)"""
    out = []
    p = 0
    for ch in w:
        out.append((p, ch))
        p += int(ch)
    return out


def refill(w, n, fills):
    """fills: dict j -> indice del riempimento"""
    res = []
    p = 0
    i = 0
    while i < len(w):
        j, r = divmod(p, 5)
        if r == 0 and j in fills:
            # salta le tessere del blocco j
            q = p
            while q < 5 * j + 4:
                q += int(w[i]); i += 1
            res.append(W4[fills[j]])
            p = q
            continue
        res.append(w[i]); p += int(w[i]); i += 1
    return ''.join(res)


def label(w, j):
    p = 0
    i = 0
    while p < 5 * j:
        p += int(w[i]); i += 1
    s = ''
    while p < 5 * j + 4:
        s += w[i]; p += int(w[i]); i += 1
    return IDX[s]


def ordered(w):
    i = w.find('2')
    if i < 0:
        return True
    b = [len(x) for x in w[i + 1:].split('2')]
    return all(b[k] <= b[k + 1] for k in range(len(b) - 1))


def lam_of(w):
    i = w.find('2')
    a = len(w) if i < 0 else i
    b = [] if i < 0 else [len(x) + 2 for x in w[i + 1:].split('2')]
    return tuple(sorted([1] * a + b, reverse=True))


if __name__ == '__main__':
    mode = sys.argv[1]
    for n in [int(x) for x in sys.argv[2:]]:
        cells = defaultdict(list)
        for w in comps(n):
            F = free_blocks(w, n)
            if mode == 'minmax':
                G = sorted({F[0], F[-1]})
            elif mode == 'min2':
                G = F[:2]
            elif mode == 'min3':
                G = F[:3]
            elif mode == 'all':
                G = F
            key = refill(w, n, {j: 0 for j in G})
            cells[(key, tuple(G))].append(w)
        bad = Counter()
        sizes = Counter()
        for (key, G), ws in cells.items():
            assert len(ws) == 5 ** len(G), (key, G, len(ws))
            S = [w for w in ws if ordered(w)]
            sizes[(len(G), len(S))] += 1
            m = len(ws) // 5
            if len(S) <= m:
                continue
            R = [pstats(lam_of(w)) for w in S]
            for ri, nm in enumerate(['crank', 'rank', 'kappa']):
                c = Counter(r[ri] % 5 for r in R)
                if max(c.values()) > m:
                    bad[nm] += 1
        print(mode, 'n', n, 'celle', len(cells), 'cattive', dict(bad), 'tipi (|G|,|S|)', sorted(sizes.items()), flush=True)
