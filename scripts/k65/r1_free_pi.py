"""k65 (giro 62): la terza coordinata senza la sbucciatura F₂.  R₁ = A₀ meno F₁ = {(κ′, collana di una taglia, π)},
π partizione QUALUNQUE (nessuna condizione sulla torre dei quozienti).  Legge intera di
L_{α,j} = α·Q(c(κ′)) + j·Q(m) su R₁(K), con π contato da p(r), |κ′| + nk + 5|π| = N = 5K + 4, 5 ∤ nk.
Atteso (prova: [q^K] V·(1/E₁) = Σ_j a_j [q^{K−5j}] V·C, 1/E₁ = C·E₅⁻⁵, e l'identità S125): equidistribuita per
K ≡ 2, 3, 4, per ogni (α, j) ∈ (ℤ/5)*².  Uso: python3 r1_free_pi.py KMAX"""
import sys
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/scripts/k62'))
sys.path.insert(0, (str(__import__('pathlib').Path(__file__).resolve().parents[2]) + '/toolkit'))
from r1_fast import neck_law
from ctk import cores_upto, pvec

KMAX = int(sys.argv[1]); NMAX = 5 * KMAX + 4
NL = neck_law(NMAX); P = pvec(KMAX + 1); cores = cores_upto(5, NMAX)
Qc = (1, 4, 4, 1)                                  # Q(c) = Σ i² c_i sulle cariche c1..c4 (mod 5)
bad_t, good_off, sizes = [], [], {}
for al in range(1, 5):
    LA = [[0] * 5 for _ in range(NMAX + 1)]
    for s, c in cores:
        LA[s][(al * sum(x * y for x, y in zip(Qc, c[1:]))) % 5] += 1
    for j in range(1, 5):
        LB = [[0] * 5 for _ in range(NMAX + 1)]
        for n in range(1, NMAX + 1):
            for k in range(1, NMAX // n + 1):
                if (n * k) % 5:
                    for v in range(5):
                        LB[n * k][(j * v) % 5] += NL[k][v]
        AB = [[0] * 5 for _ in range(NMAX + 1)]
        for s1 in range(NMAX + 1):
            for u in range(5):
                x = LA[s1][u]
                if x:
                    for t in range(NMAX + 1 - s1):
                        row = LB[t]
                        for v in range(5):
                            if row[v]:
                                AB[s1 + t][(u + v) % 5] += x * row[v]
        for K in range(KMAX + 1):
            N = 5 * K + 4
            tot = [sum(P[r] * AB[N - 5 * r][u] for r in range(K + 1)) for u in range(5)]
            sizes[K] = sum(tot)
            eq = len(set(tot)) == 1
            if K % 5 in (2, 3, 4) and not eq:
                bad_t.append((al, j, K))
            if K % 5 in (0, 1) and eq:
                good_off.append((al, j, K))
print(f"K <= {KMAX}: 16 coppie (α, j); bersagli falliti: {bad_t}; equidistribuita fuori dai bersagli: {good_off}")
print("|R₁(K)| per K = 0..8:", [sizes[K] for K in range(min(9, KMAX + 1))])
