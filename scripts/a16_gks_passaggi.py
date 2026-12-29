# Punto 2, obiezione RB-01 del referee: i passaggi di GKS resi espliciti.
# 1) Lemma di una riga per il Teorema 2: con L = (4, 1, 0, 1, 4) (crank 4n0 + n1 + n3 + 4n4) e i vettori v_k di GKS §3,
#    L(v_k) = 3 - 2k mod 5; quindi L(n) = 3 - 2 sum k alpha_k (sum alpha = 1) e il 5-ciclo sposta il crank di -2.
# 2) Teorema 3 contro la Proposizione 1 (r1 + 2r2 - 2r3 - r4, r_c = celle (i, j) con j - i = c mod 5) su ogni partizione
#    di n <= NMAX: Teorema 3 = 2 * Proposizione 1 mod 5.
import sys
sys.path.insert(0, '.')
from clib import parts
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 25
V = [(1, -1, 0, 0, 0), (0, 1, -1, 0, 0), (0, 0, 1, -1, 0), (0, 0, 0, 1, -1), (1, 1, 0, -1, -1)]
L = (4, 1, 0, 1, 4)
vals = [sum(a * b for a, b in zip(L, v)) % 5 for v in V]
assert vals == [(3 - 2 * k) % 5 for k in range(5)], vals
print('L(v_k) mod 5 =', vals, '= 3 - 2k: OK')
p5 = lambda x: ((x - 2) ** 2) % 5
tot = bad = 0
mult = None
for n in range(1, NMAX + 1):
    for lam in parts(n):
        t3 = sum(p5(p - i) - p5(i - 1) for i, p in enumerate(lam, 1)) % 5
        r = [0] * 5
        for i, p in enumerate(lam, 1):
            for j in range(1, p + 1):
                r[(j - i) % 5] += 1
        pr = (r[1] + 2 * r[2] - 2 * r[3] - r[4]) % 5
        tot += 1
        bad += (t3 != (2 * pr) % 5)
print('Teorema 3 = 2 * Proposizione 1 (mod 5) su tutte le partizioni di n <= %d:' % NMAX, tot, 'partizioni,', bad, 'eccezioni')
