"""k64: fondo di B al livello 625, famiglia «seconda cifra». Per un 5-nucleo di cariche c e taglia s, Σ i c_i ≡ s (mod 5), e
δ(κ) = (s − Σ i c_i)/5 mod 5 (= |c|²/2 mod 5) è la seconda cifra 5-adica della forma di GKS. Statistiche sulle coppie
(κ'', ρ0) di totale S: U = λ δ(κ'') + a·c + μ δ(ρ0) + b·d (mod 5), spazio di dimensione 10 su F_5 (contiene le forme
lineari, λ = μ = 0). Zeri della somma di caratteri (due primi), rette e piani negli zeri, a S = 23, 48, 73; anche sul solo
complemento del pezzo (4, 4)."""
import sys, itertools, numpy as np
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
from ctk import cores_upto
PRIMES = [(1048571, 225926), (1048391, 51196)]
coef = np.array(list(itertools.product(range(5), repeat=5)))      # (λ, a1..a4)
def zeros(S, skip4=False):
    cores = cores_upto(5, S)
    Z = np.ones((3125, 3125), bool)
    for p, g in PRIMES:
        gp = np.array([pow(g, e, p) for e in range(5)], dtype=np.int64)
        T = np.zeros((3125, S + 1), np.int64)
        for s, c in cores:
            delta = ((s - sum(i * c[i] for i in range(5))) // 5) % 5
            assert (s - sum(i * c[i] for i in range(5))) % 5 == 0
            v = np.array([delta] + list(c[1:]))
            T[:, s] = (T[:, s] + gp[coef @ v % 5]) % p
        T1 = T.copy()
        if skip4: T1[:, 4::5] = 0
        X = T1.astype(np.float64); Y = T[:, ::-1].astype(np.float64)
        M = np.zeros((3125, 3125))
        for s in range(S + 1): M = np.fmod(M + np.outer(X[:, s], Y[:, s]), p)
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
        np.save(f'zdigit_{S}{"_s4" if SK else ""}.npy', np.packbits(Z))
        V = np.array([np.concatenate([coef[i], coef[j]]) for i, j in zip(*np.nonzero(Z))]) if Z.any() else np.zeros((0, 10), int)
        W = 5 ** np.arange(9, -1, -1)
        Zb = np.zeros(5 ** 10, bool); Zb[(V @ W)] = True
        # rette: rappresentante con la prima coordinata non nulla = 1
        def norm_rows(M):
            out = []
            for r in M:
                nz = r[np.nonzero(r)[0][0]]; out.append(r * pow(int(nz), -1, 5) % 5)
            return np.unique(np.array(out), axis=0) if out else np.zeros((0, 10), int)
        Lr = norm_rows(V)
        newl = int(((Lr[:, 0] != 0) | (Lr[:, 5] != 0)).sum()) if len(Lr) else 0
        planes = set()
        for a in Lr:
            ok = np.ones(len(Lr), bool)
            for x in range(5):
                for y in range(1, 5):
                    ok &= Zb[((x * a[None, :] + y * Lr) % 5) @ W]
            for b in Lr[ok]:
                if (b == a).all(): continue
                span = frozenset(tuple(norm_rows(np.array([(x * a + y * b) % 5]))[0]) for x in range(5) for y in range(5) if (x, y) != (0, 0))
                planes.add(span)
        print(f"S = {S}{' (senza il pezzo 4,4)' if SK else ''}: zeri {len(V)}, rette {len(Lr)} (con λ o μ ≠ 0: {newl}), piani {len(planes)}", flush=True)
        for pl in list(planes)[:6]: print("   piano:", sorted(pl)[:2])
