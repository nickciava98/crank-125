"""Riga 16 (d): l'identità S125 letta sulle forme razionali P_{u,e} (coef900.gp): per ogni (α, j) ∈ (ℤ/5*)²,
g'_{α,j} = Σ_u ω^{αu} [ψ_j(1) P_{u,0} + ψ_j(2) P_{u,1}] ha coefficienti nulli in ℤ[ω] fino a q^900; e g (senza
proiezione) no (controllo che la proiezione serva). ψ_j(k) = Σ_v e_k(v) ω^{jv}, e_1 = δ0, e_2 = 1_{0,2,3}."""
import re
V = {}
for line in open('coef900.gp'):
    m = re.match(r'(\w+)=\[(.*)\];', line.strip())
    if m: V[m.group(1)] = [int(x) for x in m.group(2).split(',')]
L = len(V['P00'])
def gr(exps):  # element of Z[Z/5] from list of (coef, exponent)
    g = [0] * 5
    for c, e in exps: g[e % 5] += c
    return g
def mul(a, b): return [sum(a[i] * b[(k - i) % 5] for i in range(5)) for k in range(5)]
def iszero(g): return len(set(g)) == 1
e1 = {0: 1}; e2 = {0: 1, 2: 1, 3: 1}
ok_all = True
for al in range(1, 5):
    for j in range(1, 5):
        psi1 = gr([(c, j * v) for v, c in e1.items()]); psi2 = gr([(c, j * v) for v, c in e2.items()])
        bad_proj = 0; nz_full = 0
        for i in range(L):
            gp_ = [0] * 5; gf = [0] * 5
            for u in range(5):
                w = gr([(1, al * u)])
                t = [a + b for a, b in zip(mul(psi1, [V[f'P{u}0'][i]] + [0]*4), mul(psi2, [V[f'P{u}1'][i]] + [0]*4))]
                tf = [a + b for a, b in zip(mul(psi1, [V[f'G{u}0'][i]] + [0]*4), mul(psi2, [V[f'G{u}1'][i]] + [0]*4))]
                gp_ = [a + b for a, b in zip(gp_, mul(w, t))]; gf = [a + b for a, b in zip(gf, mul(w, tf))]
            if not iszero(gp_): bad_proj += 1
            if not iszero(gf): nz_full += 1
        ok_all &= bad_proj == 0
        print(f"(α,j)=({al},{j}): coefficienti non nulli di g' fino a q^{L-1}: {bad_proj}; di g (controllo): {nz_full}")
print("identità S125 nulla in ℤ[ω] per le 16 coppie fino a q^%d: %s" % (L - 1, ok_all))
