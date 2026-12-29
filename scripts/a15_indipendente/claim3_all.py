"""Claim 3 for every n = 9..29 (not only n = 4 mod 5)."""
from collections import Counter
from common import words, K, is_ordered, parse, crank_from_parts

for n in range(9, 30):
    ordered = [w for w in words(n) if is_ordered(w)]
    mism = 0
    for w in ordered:
        a, ts = parse(w)
        lam = sorted([t + 2 for t in ts] + [1] * a, reverse=True)
        mism += crank_from_parts(lam) != K(w)
    c = Counter(K(w) for w in ordered)
    print(n, len(ordered), [c[r] for r in range(5)], "mismatch", mism, flush=True)
