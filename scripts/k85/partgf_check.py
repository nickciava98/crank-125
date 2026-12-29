"""Controllo di lean-pi/Pi/PartGF.lean: i coefficienti di 1/prod_{k<=N}(1-x^k) (serie troncata, come E1s) sono il
numero delle partizioni enumerate, n <= 40; negativo: con prod (1-x^k)^2 no."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from clib import parts
N = 40
E = [1] + [0] * N
for k in range(1, N + 1):
    for i in range(N, k - 1, -1): E[i] -= E[i - k]
inv = [0] * (N + 1); inv[0] = 1
for n in range(1, N + 1): inv[n] = -sum(E[j] * inv[n - j] for j in range(1, n + 1))
p = [sum(1 for _ in parts(n)) for n in range(N + 1)]
E2 = [sum(E[j] * E[n - j] for j in range(n + 1)) for n in range(N + 1)]
inv2 = [0] * (N + 1); inv2[0] = 1
for n in range(1, N + 1): inv2[n] = -sum(E2[j] * inv2[n - j] for j in range(1, n + 1))
bad = sum(1 for n in range(N + 1) if inv[n] != p[n]); neg = sum(1 for n in range(N + 1) if inv2[n] != p[n])
print(f"n <= {N}: discordanze {bad}; negativo {neg}"); print("OK" if bad == 0 and neg > 0 else "FALLITO")
