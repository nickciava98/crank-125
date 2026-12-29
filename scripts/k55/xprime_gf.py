"""k55: |X'_S| per convoluzione (controprova dei totali di perm_obstr.py): 6-uple di 5-nuclei con tutti i residui
in 0..3, totale S, sum i|rho_i| = 0 (mod 5)."""
import sys
from collections import defaultdict
sys.path.insert(0, "../toolkit")
import ctk
Smax = int(sys.argv[1])
cnt = [0] * (Smax + 1)
for s, c in ctk.cores_upto(5, Smax):
    if s % 5 != 4: cnt[s] += 1
G = {(0, 0): 1}
for i in range(5):
    H = defaultdict(int)
    for (m, mu), v in G.items():
        for k in range(Smax + 1 - m):
            if cnt[k]: H[(m + k, (mu + i * k) % 5)] += v * cnt[k]
    G = H
for S in range(4, Smax + 1, 5):
    print(S, sum(cnt[a] * G.get((S - a, 0), 0) for a in range(S + 1)))
