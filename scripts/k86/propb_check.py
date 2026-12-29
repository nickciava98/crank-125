"""Giro 79: check of Pi/PropB.lean from the Lean file itself. Parses numB{M} and fB{M}, enumerates all pairs (c, d) of
charge vectors with |kappa| + |kappa'| = T for T <= 34, T = 2, 3, 4 mod 5, and checks: g maps the pairs of total T into
themselves and is injective, f(g x) = f(x) + 1 mod 5, and the five fibres of f have the same size. Negative control:
the form f + c1 (not invariant under the shift) is not equidistributed."""
import re, sys, itertools
from collections import Counter
src = open(sys.argv[1]).read()
def py(e):
    for a, b in (("x.1.c", "c"), ("x.2.c", "d")):
        e = re.sub(re.escape(a) + r"(\d)", lambda m: f"{b}[{m.group(1)}]", e)
    return e
NUM = {M: [py(t.strip()) for t in re.search(rf"def numB{M} .*?!\[(.*?)\]\n", src, re.S).group(1).split("), (")] for M in (2, 3, 4)}
NUM = {M: [t.strip("()") for t in v] for M, v in NUM.items()}
F = {M: py(re.search(rf"def fB{M} .*?:= (.*)\n", src).group(1)) for M in (2, 3, 4)}
def size(c):  # |kappa| from 2|kappa| = 5 sum c_i^2 + 2 sum i c_i, c0 = -sum
    q = sum(c[1:]) ** 2 + sum(v * v for v in c[1:]); return (5 * q + 2 * sum(i * c[i] for i in range(1, 5))) // 2
R = 6
vecs = [(0,) + v for v in itertools.product(range(-R, R + 1), repeat=4)]
bysize = {}
for v in vecs:
    s = size(v)
    if s <= 34: bysize.setdefault(s, []).append(v)
bad = 0; neg_equi = 0; checked = 0
for T in range(35):
    M = T % 5
    if M not in (2, 3, 4): continue
    pairs = [(c, d) for s in range(T + 1) for c in bysize.get(s, []) for d in bysize.get(T - s, [])]
    S = set(pairs); img = set(); cnt = Counter(); cneg = Counter()
    for c, d in pairs:
        nums = [eval(t) for t in NUM[M]]
        if any(n % 5 for n in nums): bad += 1; continue
        g = [n // 5 for n in nums]; gc, gd = (0,) + tuple(g[:4]), (0,) + tuple(g[4:])
        if (gc, gd) not in S: bad += 1
        img.add((gc, gd))
        fx = eval(F[M]); c_, d_ = c, d; c, d = gc, gd; fg = eval(F[M]); c, d = c_, d_
        if (fg - fx - 1) % 5: bad += 1
        cnt[fx % 5] += 1; cneg[(fx + c[1]) % 5] += 1
    if len(img) != len(pairs): bad += 1
    if len(set(cnt.values())) != 1 or len(cnt) != 5: bad += 1
    if len(set(cneg.values())) != 1: neg_equi += 1
    checked += 1
    print(f"T={T}: {len(pairs)} pairs, fibres {sorted(cnt.values())}")
print(f"{checked} totals checked, discrepancies {bad}; negative control (f + c1) not equidistributed on {neg_equi} of {checked}")
