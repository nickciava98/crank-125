"""Controllo positivo della famiglia «seconda cifra» su un solo nucleo: 5-nuclei di taglia s ≡ 24 (mod 25) (a5(25m+24) =
25 a5(m), GKS/Garvan: un crank (Z/5)^2 sui nuclei esiste). Statistiche λ δ(κ) + a·c: rette e piani negli zeri."""
import sys, itertools, numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
from ctk import cores_upto
from bbot_digit import PRIMES, coef, normal
for s0 in map(int, sys.argv[1:]):
    cores = [c for s, c in cores_upto(5, s0) if s == s0]
    Z = np.ones(3125, bool)
    for p, g in PRIMES:
        gp = np.array([pow(g, e, p) for e in range(5)], dtype=np.int64)
        tot = np.zeros(3125, np.int64)
        for c in cores:
            delta = ((s0 - sum(i * c[i] for i in range(5))) // 5) % 5
            tot = (tot + gp[coef @ np.array([delta] + list(c[1:])) % 5]) % p
        Z &= tot == 0
    Z[0] = False
    lines = sorted({normal(v) for v in coef[Z]}); Ls = set(lines)
    planes = set()
    for i, a in enumerate(lines):
        for b in lines[i + 1:]:
            span = [normal([(x * u + y * v) % 5 for u, v in zip(a, b)]) for x in range(5) for y in range(5) if (x, y) != (0, 0)]
            if all(l in Ls for l in span): planes.add(frozenset(span))
    print(f"s = {s0}: nuclei {len(cores)}, rette {len(lines)} (con λ ≠ 0: {sum(1 for l in lines if l[0])}), piani {len(planes)}; uno: {sorted(next(iter(planes)))[:2] if planes else '-'}")
