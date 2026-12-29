"""k64: fondo di B al livello 625. Coppie di 5-nuclei (κ'', ρ0) con |κ''| + |ρ0| = S (S ≡ 23 mod 25 ai bersagli
n ≡ 599 mod 625; per S ≡ 2, 3, 4 mod 5 il Teorema B dà f lineare equidistribuita). Forme lineari in 8 coordinate
(c1..c4, d1..d4) mod 5: zeri della somma di caratteri in F_p (due primi), poi rette e piani negli zeri.
Un piano negli zeri = due statistiche lineari congiuntamente equidistribuite in (Z/5)^2 sulle coppie di totale S."""
import sys, itertools, numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
from ctk import cores_upto
PRIMES = [(1048571, 225926), (1048391, 51196)]
coef4 = np.array(list(itertools.product(range(5), repeat=4)))
def zeros(S, skip4=False):
    cores = cores_upto(5, S)
    Z = np.ones((625, 625), bool)
    for p, g in PRIMES:
        gp = np.array([pow(g, e, p) for e in range(5)], dtype=np.int64)
        A = np.zeros((625, S + 1), np.int64)
        for s, c in cores: A[:, s] = (A[:, s] + gp[coef4 @ np.array(c[1:]) % 5]) % p
        A2 = A.copy()
        if skip4: A[:, 4::5] = 0          # primo nucleo con |κ''| ≢ 4
        # pair[a, b] = Σ_s A[a, s] A[b, S - s]
        Af = A.astype(np.float64); Bf = A2[:, ::-1].astype(np.float64)
        M = np.zeros((625, 625))
        for s in range(S + 1):           # somme parziali per restare esatti in float
            M = np.fmod(M + np.outer(Af[:, s], Bf[:, s]), p)
        Z &= (M == 0)
    Z[0, 0] = False
    return Z
def normal(d):
    nz = next(v for v in d if v); inv = pow(int(nz), -1, 5)
    return tuple(int(v) * inv % 5 for v in d)
if __name__ == '__main__':
  SK = '--skip4' in sys.argv
  for S in [int(a) for a in sys.argv[1:] if a[0] != '-']:
      Z = zeros(S, SK)
      vecs = [tuple(coef4[a]) + tuple(coef4[b]) for a, b in zip(*np.nonzero(Z))]
      lines = sorted({normal(v) for v in vecs}); Ls = set(lines)
      planes = set()
      for i, a in enumerate(lines):
          for b in lines[i + 1:]:
              span = [normal([(x * u + y * v) % 5 for u, v in zip(a, b)]) for x in range(5) for y in range(5) if (x, y) != (0, 0)]
              if all(l in Ls for l in span): planes.add(frozenset(span))
      print(f"S = {S}: zeri {len(vecs)}, rette {len(lines)}, piani {len(planes)}", flush=True)
      for pl in list(planes)[:5]: print("   piano:", sorted(pl)[:2])
