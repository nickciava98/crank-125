"""k46 (riga 14, giro 52): variante con g che DIPENDE dalla cella di Garvan.

Per un sottoinsieme di k coordinate (fra le 19 di k46_full) e una cella C, serve una partizione dei
5^k valori in 5 classi, ognuna di peso M[C][y] totale |C|/5. Le celle sono indipendenti: basta UNA
cella senza partizione per escludere ogni g(C, y). Test esatto: DFS bin-completion (riempie una
classe alla volta fino a q, valori in ordine decrescente, simmetria fra classi rotta).

Uso: python3 k46_percella.py k m19_74.bin
"""
import itertools
import sys

import numpy as np

LAB = ["c1", "c2", "c3", "c4", "m0", "m1", "m2", "m3", "m4",
       "r0", "r1", "r2", "r3", "r4", "g0", "g1", "g2", "g3", "g4"]
NC = len(LAB)
CAP = 2_000_000


def subsets(k):
    return list(itertools.combinations(range(NC), k))


def load(path):
    d = np.fromfile(path, dtype=np.int64)
    n2, n3 = len(subsets(2)), len(subsets(3))
    o1 = 25 + NC * 125
    o2 = o1 + n2 * 625
    assert o2 + n3 * 25 * 125 == len(d)
    tot = d[:25]
    return tot[0] // 5, {1: d[25:o1].reshape(NC, 25, 5),
                         2: d[o1:o2].reshape(n2, 25, 25),
                         3: d[o2:].reshape(n3, 25, 125)}


def partition5(w, q):
    """True se i pesi w si dividono in 5 classi di somma q; None se supera CAP nodi."""
    w = sorted((x for x in w if x), reverse=True)
    if sum(w) != 5 * q or (w and w[0] > q):
        return False
    used = [False] * len(w)
    nodes = [0]

    def fill(bins_left, rem, start):
        nodes[0] += 1
        if nodes[0] > CAP:
            raise TimeoutError
        if rem == 0:
            if bins_left == 1:
                return True
            first = next(i for i in range(len(w)) if not used[i])
            used[first] = True
            ok = fill(bins_left - 1, q - w[first], first + 1)
            used[first] = False
            return ok
        last = None
        for i in range(start, len(w)):
            if used[i] or w[i] > rem or w[i] == last:
                continue
            used[i] = True
            ok = fill(bins_left, rem - w[i], i + 1)
            used[i] = False
            if ok:
                return True
            last = w[i]
        return False

    first = 0
    used[first] = True
    try:
        return fill(5, q - w[first], 1)
    except TimeoutError:
        return None


def main():
    k = int(sys.argv[1])
    q, S = load(sys.argv[2])
    tally = {}
    for si, c in enumerate(subsets(k)):
        M = S[k][si]
        verdict = "FEASIBLE in ogni cella"
        und = 0
        for C in range(25):
            r = partition5(M[C].tolist(), q)
            if r is False:
                verdict = f"infeasible (cella {C})"
                break
            if r is None:
                und += 1
        if verdict.startswith("FEASIBLE") and und:
            verdict = f"non deciso ({und} celle oltre il tetto)"
        key = verdict.split()[0]
        tally[key] = tally.get(key, 0) + 1
        print(f"({','.join(LAB[i] for i in c)}) {verdict}", flush=True)
    print(f"TOT k={k} (g dipendente dalla cella) {sys.argv[2]}: {tally}", flush=True)


if __name__ == "__main__":
    main()
