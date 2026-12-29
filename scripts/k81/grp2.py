# riga 7, giro 72: G con riflessioni in vettori n di norma Q(n) in {8, 10, 6, 9} : il gruppo è finito?
import itertools, sys
from fractions import Fraction as F
exec(open("grp.py").read().split("for name, gs in")[0])
Qd = [1, 1, 1, 5]
def refl(n):
    Qn = sum(Qd[i] * n[i] * n[i] for i in range(4))
    # s(y) = y - 2 B(y,n)/Q(n) n, B(y,n) = sum Qd_i y_i n_i
    return tuple(tuple(F(int(i == j)) - F(2 * Qd[j] * n[j] * n[i], Qn) for j in range(4)) for i in range(4))
for n in [(1, 1, 1, 1), (2, 1, 0, 1), (1, 0, 0, 1), (2, 0, 0, 1), (1, 1, 1, 0)]:
    s = refl(n)
    c = closure(gens + [s], cap=50000)
    print("n", n, "Q(n)", sum(Qd[i]*n[i]*n[i] for i in range(4)), "isometria", isom(s), "ordine <G, s_n>:", None if c is None else len(c),
          "" if c is None else "denominatori %s" % sorted({x.denominator for m in c for row in m for x in row}))
