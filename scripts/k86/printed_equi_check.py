"""Giro 79, RN-001: why the article's reading of the last floor of Garvan (3.7) is forced, independently of Lemma 2.1.
For n = 24 and 49 count the 25 cells of Garvan's Theorem 3.4 (c1, c3) / (c1, r2 - r3) with c3 in the article's reading
(dummy bead y_i = i mod 5 in [-l-5, -l-1]) and in the printed reading [(l - i - 1)/5]. Theorem 3.4 says every cell has
p(n)/25 partitions: only the article's reading satisfies it."""
import sys
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else ".")
sys.argv = [sys.argv[0], "0", sys.argv[1] if len(sys.argv) > 1 else "."]
from content_check import parts, rvec
from garvan2_check import c3_lean
from collections import Counter
for n in (24, 49):
    cnt = {False: Counter(), True: Counter()}
    for lam in parts(n):
        r = rvec(lam)
        s = r[0] - sum(r[i]**2 - r[i]*r[(i+1) % 5] for i in range(5))
        c1 = (2*r[1] - r[2] + r[3] - 2*r[4]) % 5
        for pr in (False, True):
            second = (r[2] - r[3]) % 5 if s % 5 == 0 else c3_lean(lam, pr) % 5
            cnt[pr][(c1, second)] += 1
    for pr, name in ((False, "article"), (True, "printed")):
        v = [cnt[pr][(a, b)] for a in range(5) for b in range(5)]
        print(f"n={n} {name}: min {min(v)}, max {max(v)}, equidistributed {min(v) == max(v)}")
