import sys
from collections import Counter
from base import *

t = 5
# 1) p(n) Euler vs enumeration
for n in range(0, 31):
    assert p(n) == sum(1 for _ in partitions(n)), n
print("p(n) ricorrenza = enumerazione, n<=30")

# 2) s(lambda) formula = sum |Q_i|, core abacus = core by rim hook removal, size identity
nchk = 0
for n in range(0, 21):
    for lam in partitions(n):
        r = rvec(lam, t)
        core, quot = abacus(lam, t)
        core2, quot2 = abacus(lam, t, B=t * (len(lam) // t + 4))
        assert core == core2 and quot == quot2
        s = sum(sum(q) for q in quot)
        assert s_formula(r, t) == s, (lam, r, s)
        assert core == remove_rim_hooks_core(lam, t), (lam, core)
        assert is_core(core, t)
        assert n == sum(core) + t * s
        rc = rvec(core, t)
        assert all(r[k] == rc[k] + s for k in range(t))
        nchk += 1
print(f"s(lam)=sum|Q_i|, nucleo abaco = nucleo per rimozione uncini, r(lam)=r(core)+s: {nchk} partizioni n<=20 OK")

# 3) core counts by hook definition vs abacus-charge enumeration vs bijection
import cores
cc = cores.core_counts(5, 30)
for n in range(0, 31):
    bf = sum(1 for lam in partitions(n) if is_core(lam, t))
    assert bf == cc[n], (n, bf, cc[n])
    assert p(n) == sum(cc[n - t * s] * tuples_count(t, s) for s in range(n // t + 1))
print("numero 5-nuclei: definizione via uncini = enumerazione abaco, n<=30; p(n)=sum nuclei*N(s) OK")
print("conteggi 5-nuclei 0..30:", [cc[n] for n in range(31)])
