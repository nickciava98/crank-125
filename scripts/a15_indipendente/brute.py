"""Brute force check of claims 1, 2, 3 from the definitions only."""
import sys
from collections import Counter, defaultdict
from common import words, K, in_lambda, is_ordered, parse, crank_from_parts, cell_template


def analyse(n):
    W = words(n)
    cells = defaultdict(list)
    for w in W:
        templ, key, m = cell_template(w, n)
        cells[templ].append((key, w, m))
    invalid = 0
    s = {}
    for templ, members in cells.items():
        m = members[0][2]
        assert len(members) == 5 * m, (templ, len(members))
        assert len({k for k, _, _ in members}) == 5 * m
        V = Counter(K(w) for _, w, _ in members if in_lambda(w))
        if any(c > m for c in V.values()):
            invalid += 1
            continue
        rest = []
        for r in range(5):
            rest += [r] * (m - V[r])
        non = sorted((k, w) for k, w, _ in members if not in_lambda(w))
        assert len(non) == len(rest)
        for (k, w), val in zip(non, rest):
            s[w] = val
        for k, w, _ in members:
            if in_lambda(w):
                s[w] = K(w)
    E = [w for w in W if not is_ordered(w)]
    sclass = None
    if invalid == 0:
        sclass = [Counter(s[w] for w in E)[r] for r in range(5)]
    ordered = [w for w in W if is_ordered(w)]
    # claim 3a: K equals crank on the sorted partition
    mism = 0
    for w in ordered:
        a, ts = parse(w)
        lam = sorted([t + 2 for t in ts] + [1] * a, reverse=True)
        if crank_from_parts(lam) != K(w):
            mism += 1
    kclass = [Counter(K(w) for w in ordered)[r] for r in range(5)]
    return dict(n=n, W=len(W), cells=len(cells), invalid=invalid, E=len(E),
                s_classes_on_E=sclass, ordered=len(ordered), claim3_mismatch=mism,
                K_classes_on_ordered=kclass)


if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        print(analyse(n), flush=True)
