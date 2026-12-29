# Ramo T §7 (12/12/2026): progressioni dello scarto di periodo M = mcm(z(T), T). Per ogni classe r mod M con
# r = -1 mod z(T), cerca il primo n = r (mod M) con T non divisore di p(n) (p esatto fino a NMAX).
# Uso: t02_progressioni.py [NMAX]
import sys
from math import lcm
N = int(sys.argv[1]) if len(sys.argv) > 1 else 9000
p = [0] * (N + 1); p[0] = 1
for k in range(1, N + 1):
    for n in range(k, N + 1):
        p[n] += p[n - k]


def z(t, a):
    return {5: 5, 7: 8, 11: 10}[t] * t ** (a - 1)


for (t, a) in [(5, 1), (5, 2), (5, 3), (5, 4), (7, 1), (7, 2), (7, 3), (11, 1), (11, 2)]:
    T = t ** a; Z = z(t, a); M = lcm(Z, T)
    out = {}
    for r in range(Z - 1, M, Z):
        n = r
        while n <= N and p[n] % T == 0:
            n += M
        out[r] = (n, p[n] % T) if n <= N else ('nessun controesempio fino a', N)
    sopr = [r for r, v in out.items() if v[0] == 'nessun controesempio fino a']
    print(f'T={T} z={Z} M={M} classi senza controesempio: {sopr}')
    print('   primo controesempio (n, p(n) mod T) per classe:', {r: v for r, v in out.items() if r not in sopr})
print('p(3124) mod 3125 =', p[3124] % 3125, '; p(124) mod 125 =', p[124] % 125, '; p(24) mod 25 =', p[24] % 25)
