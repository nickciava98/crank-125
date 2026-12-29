"""Cross-check: parts.c class counts (direct enumeration) vs factorization T_a * W_b at t=11, n=N."""
import os
import random
import subprocess
import sys

from common import HERE, T_dist, V_dist, W_dist, load_cores, partition_numbers

t = 11
n = int(sys.argv[1]) if len(sys.argv) > 1 else 72
rnd = random.Random(116)
pairs = [[0] + [rnd.randrange(t) for _ in range(t - 1)] + sorted(rnd.randrange(t) for _ in range(t))
         for _ in range(6)]
pf = os.path.join(HERE, f"pairs_vsfact_n{n}.txt")
with open(pf, "w") as fh:
    for pr in pairs:
        fh.write(" ".join(map(str, pr)) + "\n")
out = subprocess.check_output([os.path.join(HERE, "parts"), str(t), str(n), pf], text=True).splitlines()
hist_c = [list(map(int, line.split(":")[1].split())) for line in out if line.startswith("pair")]
sizes, C = load_cores(t, n)
p = partition_numbers(n)
ok = out[0] == f"total {p[n]} badsize 0"
for pr, hc in zip(pairs, hist_c):
    V = V_dist(T_dist(pr[:t], sizes, C, t, n), W_dist(pr[t:], t, n // t, p), t)
    ok &= V == hc
print(f"t=11 n={n}: {out[0]}; {len(pairs)} pairs, enumeration == factorization: {ok}")
