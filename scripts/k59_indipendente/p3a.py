"""Point 3(a): for 3000 random forms a (seed) plus the listed forms, find ALL multisets b with V(a,b)=0
at t=11, n=116, and compare with the given list of zero pairs.
Usage: p3a.py SEED [zero_list_file]
zero_list_file: one zero pair per line, 22 integers a_0..a_10 b_0..b_10 (b in any order)."""
import random
import sys
import time

import numpy as np

from zeros import ZeroFinder

t, n = 11, 116
seed = int(sys.argv[1])
given = []
if len(sys.argv) > 2:
    for line in open(sys.argv[2]):
        v = [int(x) for x in line.replace(",", " ").replace("(", " ").replace(")", " ").split()]
        if len(v) == 2 * t:
            given.append((tuple(v[:t]), tuple(sorted(v[t:]))))
rnd = random.Random(seed)
forms = {tuple([0] + [rnd.randrange(t) for _ in range(t - 1)]) for _ in range(3000)}
nrandom = len(forms)
forms |= {a for a, _ in given}
forms = sorted(forms)
t0 = time.time()
zf = ZeroFinder(t, n)
print(f"setup {time.time() - t0:.1f}s, primes {zf.primes}, multisets {len(zf.B)}, cores {len(zf.C)}", flush=True)
zeros, cand = zf.find(np.array(forms), chunk=100)
print(f"forms tested={len(forms)} (random distinct={nrandom}, seed={seed}) modular candidates={cand} "
      f"exact zeros={len(zeros)} time={time.time() - t0:.1f}s", flush=True)
with open(f"p3a_zeros_seed{seed}.txt", "w") as fh:
    for a, b, V in zeros:
        fh.write(" ".join(map(str, a + b)) + "\n")
found = {(a, tuple(sorted(b))) for a, b, _ in zeros}
if given:
    fs = set(forms)
    given_set = {g for g in given if g[0] in fs}
    missing = given_set - found
    extra = found - given_set
    print(f"given zero pairs={len(given)}; on tested forms={len(given_set)}; found={len(found)}; "
          f"missing(given, not found)={len(missing)}; extra(found, not given)={len(extra)}")
    for x in sorted(missing)[:20]:
        print("MISSING", x)
    for x in sorted(extra)[:20]:
        print("EXTRA", x)
    print("POINT3a", "CONFERMA" if not missing and not extra else "DISACCORDO")
