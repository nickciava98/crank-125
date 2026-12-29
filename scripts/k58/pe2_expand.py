"""Control of pair_exact2: expanding the zeros found on the representatives by all units k of Z/t^2 must give exactly the
set of exact level-t^2 zeros (Theorem G, k06/g3 with two primes).  Usage: pe2_expand.py t pe2.pkl exact_zeros.pkl"""
import sys, pickle
t = int(sys.argv[1]); T2 = t * t
R = pickle.load(open(sys.argv[2], "rb")); X = pickle.load(open(sys.argv[3], "rb"))
units = [k for k in range(1, T2) if k % t]
found = set()
for a0, b0, ntest, nc, zeros in R:
    for al, b in zeros:
        a = tuple((x + t * y) % T2 for x, y in zip(a0, al))
        for k in units: found.add((tuple(k * x % T2 for x in a), tuple(sorted(k * x % T2 for x in b))))
true = {(tuple((x + t * y) % T2 for x, y in zip(a0, al)), tuple(b)) for a0, al, b in X}
print(f"expanded zeros {len(found)}, exact zeros {len(true)}, equal: {found == true}")
