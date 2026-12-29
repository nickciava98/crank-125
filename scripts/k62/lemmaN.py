"""k62: Lemma N (prova come identità esatta di funzioni razionali in Q(ω)[x]).
Collane di una taglia, rappresentante canonico m ∈ N^5 a minimo nullo, Σm = k, Σ i·m_i ≡ 0; Q(m) = Σ i²·m_i.
β_k(j) = Σ_m ω^{jQ(m)}. Funzione generatrice: Σ_k β_k(j) x^k = (1 − x^5)·(1/5)Σ_{s∈Z/5} Π_i 1/(1 − x ω^{s i + j i²})
(media su s = vincolo Σ i m_i ≡ 0; il fattore 1 − x^5 toglie il traslato diagonale, che sposta Σ i m e Σ i² m di
10 e 30 ≡ 0). Enunciato: = 1 + Σ_{r=1..4} ψ_j(r) x^r/(1 − x^5), ψ_j(r) = Σ_v e_r(v) ω^{jv},
e_1 = δ_0, e_4 = −δ_0, e_2 = 1_{0,2,3}, e_3 = 1_{1,4}. Si moltiplica per (1 − x^5)^2 = Π_e (1 − xω^e)^2 e si
confrontano polinomi in x con coefficienti in Q[z]/(Φ5(z))."""
import sympy as sp
x, z = sp.symbols('x z')
PHI = z**4 + z**3 + z**2 + z + 1
def red(p):
    p = sp.Poly(sp.expand(p), x)
    return sp.Poly(sum(sp.rem(sp.expand(c), PHI, z) * x**m[0] for m, c in p.terms()), x)
E = {0: [0], 1: [0], 2: [0, 2, 3], 3: [1, 4]}
ok = True
for j in range(1, 5):
    lhs = 0
    for s in range(5):
        mult = [0]*5
        for i in range(5): mult[(s*i + j*i*i) % 5] += 1
        term = 1
        for e in range(5): term *= (1 - x*z**e)**(2 - mult[e])
        lhs += term
    lhs = red(sp.Rational(1, 5) * (1 - x**5) * lhs)
    psi = {1: z**0, 4: -z**0, 2: sum(z**((j*v) % 5) for v in E[2]), 3: sum(z**((j*v) % 5) for v in E[3])}
    rhs = red((1 - x**5)**2 + (1 - x**5)*sum(psi[r]*x**r for r in range(1, 5)))
    d = red(lhs.as_expr() - rhs.as_expr())
    print(f"j={j}: differenza = {d.as_expr()}")
    ok &= d.is_zero
print("Lemma N:", "IDENTITÀ ESATTA" if ok else "FALSO")
