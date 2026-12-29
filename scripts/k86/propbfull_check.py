"""Giro 79: check of the constant part of t_B (Pi/PropBfull.lean) from the definitions. For M <= 40, M = 2, 3, 4 mod 5,
the constant part of B(M) is {(kappa'', R) : kappa'' a 5-core, |kappa''| + |R| = M}, with t_B = f(Phi kappa'', Phi core R)
and f parsed from Pi/PropB.lean; the charges of core R are those of R (content_check.charges). Checks that the five
fibres have the same size. Negative control: the form f + c1, not shifted by the map g of Proposition B."""
import re, sys, itertools
from collections import Counter
sys.path.insert(0, sys.argv[2] if len(sys.argv) > 2 else '.')
from content_check import parts, core_weight
src = open(sys.argv[1]).read()
def py(e):
    for a, b in (("x.1.c", "c"), ("x.2.c", "d")):
        e = re.sub(re.escape(a) + r"(\d)", lambda m: f"{b}[{m.group(1)}]", e)
    return e
F = {M: py(re.search(rf"def fB{M} .*?:= (.*)\n", src).group(1)) for M in (2, 3, 4)}
def size(c):
    q = sum(c[1:]) ** 2 + sum(v * v for v in c[1:]); return (5 * q + 2 * sum(i * c[i] for i in range(1, 5))) // 2
MAXM = 40
bysize = {}
for v in itertools.product(range(-7, 8), repeat=4):
    c = (0,) + v; s = size(c)
    if s <= MAXM: bysize.setdefault(s, []).append(c)
def charges(lam):
    m = max(1, (len(lam) + 4) // 5); n, _ = core_weight(lam, m); return (0,) + tuple(n[1:5])
def conj(lam):
    return tuple(sum(1 for x in lam if x > j) for j in range(lam[0])) if lam else ()
ch = {r: [charges(lam) for lam in parts(r)] for r in range(MAXM + 1)}
bad = 0; neg = 0; tot = 0
for M in range(MAXM + 1):
    if M % 5 not in (2, 3, 4): continue
    f = F[M % 5]; cnt = Counter(); cneg = Counter()
    for r in range(M + 1):
        for d in ch[r]:
            for c in bysize.get(M - r, []):
                fv = eval(f); cnt[fv % 5] += 1; cneg[(fv + c[1]) % 5] += 1
    ok = len(cnt) == 5 and len(set(cnt.values())) == 1
    bad += not ok; neg += len(set(cneg.values())) != 1 or len(cneg) != 5; tot += 1
    print(f"M={M}: constant part {sum(cnt.values())}, fibres {sorted(cnt.values())}")
print(f"{tot} values of M checked, discrepancies {bad}; negative control (f + c1) not equidistributed on {neg} of {tot}")
