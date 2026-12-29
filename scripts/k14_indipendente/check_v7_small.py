# Brute force (enumerated partitions) vs core/quotient generating function, n<=26.
import sys; sys.path.insert(0, '.')
from v7lib import *
ok = True
for n in range(0, 27):
    bp = brute_pairs(n); gp = gf_pairs(n)
    same = (bp == gp)
    ok &= same
    if not same: print("MISMATCH n=", n)
print("abacus identity |lam|=|c|+5|m| and (c,m)-multiplicities brute==GF for n=0..26:", ok)
print("p(124) =", p(124), " p(124) mod 125 =", p(124) % 125)
