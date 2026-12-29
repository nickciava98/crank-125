"""Block obstruction (13/12/2026). good(k) = residues r mod 5 such that 5 | #(k-tuples of 5-cores of total size n)
for every n = r (mod 5) (read from the generating function up to N). For each residue vector of a 6-tuple with sum
= 4 (mod 5): is there a pair of disjoint nonempty position sets S1, S2 with sum of residues on S_j in good(|S_j|)?
Also with the mod-25 refinement: good25(k) and size vectors mod 25 with one block S whose 25-residue is in good25(|S|).
Usage: python3 blocks.py N"""
import itertools
import sys
from collections import Counter
from ctk import cores_upto

N = int(sys.argv[1])
cnt = Counter(s for s, c in cores_upto(5, N))
C = [cnt[i] for i in range(N + 1)]
P = [1] + [0] * N
good, good25 = {}, {}
for k in range(1, 7):
    P = [sum(P[i] * C[m - i] for i in range(m + 1)) for m in range(N + 1)]
    good[k] = {r for r in range(5) if all(P[n] % 5 == 0 for n in range(r, N + 1, 5))}
    good25[k] = {r for r in range(25) if all(P[n] % 25 == 0 for n in range(r, N + 1, 25))}
print('good mod 5:', good)
print('good mod 25:', good25)
pos = range(6)
subsets = [S for k in range(1, 6) for S in itertools.combinations(pos, k)]
bad = Counter()
total = Counter()
for res in itertools.product(range(5), repeat=6):
    if sum(res) % 5 != 4:
        continue
    key = tuple(sorted(res))
    gs = [set(S) for S in subsets if sum(res[i] for i in S) % 5 in good[len(S)]]
    ok = any(not (a & b) for a, b in itertools.combinations(gs, 2))
    total[key] += 1
    if not ok:
        bad[key] += 1
print('residue multisets with sum 4: %d; without two disjoint good blocks: %d' % (len(total), len(bad)))
for k, v in sorted(bad.items()):
    print('  ', k, v, 'of', total[k])
