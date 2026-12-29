"""k53: |X_S| contato su nuclei VERI (ctk.cores_upto, verificati con ctk.core), non dalla funzione generatrice:
X_S = 6-uple (k', rho_0..rho_4) di 5-nuclei, totale S, sum i|rho_i| = 0 (mod 5), |k'| != 4 (mod 5)."""
import sys
sys.path.insert(0, "../toolkit")
import ctk
Smax = int(sys.argv[1])
cnt = [0] * (Smax + 1)
for s, c in ctk.cores_upto(5, Smax): cnt[s] += 1
# convoluzione con traccia di mu
from collections import defaultdict
G = {(0, 0): 1}
for i in range(5):
    H = defaultdict(int)
    for (m, mu), v in G.items():
        for k in range(Smax + 1 - m):
            if cnt[k]: H[(m + k, (mu + i * k) % 5)] += v * cnt[k]
    G = H
for S in range(4, Smax + 1, 5):
    X = sum(cnt[a] * G.get((S - a, 0), 0) for a in range(S + 1) if a % 5 != 4)
    print(S, X, X % 5)
