"""Block obstruction mod 25 (13/12/2026): 6-tuples of 5-cores with size residues mod 25 summing to 24. A class is
'split' if it has a block S (|S| < 6) with residue sum in good25(|S|) (a (Z/5)^2 unit on S is not excluded by
counting) or two disjoint blocks with residue sums mod 5 in good(|S_j|). Prints the classes (multisets mod 25)
that are not split, with the number of size vectors they carry at N. Usage: python3 blocks25.py N"""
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
subsets = [S for k in range(1, 6) for S in itertools.combinations(range(6), k)]
bad = []
for ms in itertools.combinations_with_replacement(range(25), 6):
    if sum(ms) % 25 != 24:
        continue
    if any(sum(ms[i] for i in S) % 25 in good25[len(S)] for S in subsets):
        continue
    gs = [set(S) for S in subsets if sum(ms[i] for i in S) % 5 in good[len(S)]]
    if any(not (a & b) for a, b in itertools.combinations(gs, 2)):
        continue
    bad.append(ms)
print('classes mod 25 with sum 24 not split: %d' % len(bad))
print('their residues mod 5:', Counter(tuple(sorted(x % 5 for x in ms)) for ms in bad))
