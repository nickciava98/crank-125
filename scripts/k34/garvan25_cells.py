"""RN-002 (adversarial review, giro 43): Garvan's crank mod 25 (toolkit/ctk.garvan25) is constant on every core cell
(s, r(core), w) mod 5, by enumeration of P_n, n = 24, 49."""
import sys
from collections import defaultdict
sys.path.insert(0, '../../toolkit')
from ctk import parts, garvan25, core, quotient_sizes, rvec
for n in (24, 49):
    vals = defaultdict(set); cnt = defaultdict(int)
    for lam in parts(n):
        m = quotient_sizes(lam, 5)
        cell = (sum(m) % 5, tuple(x % 5 for x in rvec(core(lam, 5), 5)), sum(i * x for i, x in enumerate(m)) % 5)
        g = garvan25(lam); vals[cell].add(g); cnt[g] += 1
    print(f'n = {n}: {len(vals)} cells, garvan25 not constant on {sum(len(v) > 1 for v in vals.values())}, '
          f'equidistributed in 25 classes: {len(cnt) == 25 and len(set(cnt.values())) == 1}')
