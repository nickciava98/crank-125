"""k60: |B| e |A0| nella base di Watson x_k = q^k E5^{6k+6}/E1^{6k+7}.
Da gf_a0.py: U5(1/E^5) = (E5^25/E1^30)·q^4·Σ_j a_j u^j (j=-4..4), u = qR(q)^5, palindromo con segno: a_{-j} = (-1)^j a_j.
Allora è un polinomio in v = u^{-1} - u = 11 + Z, Z = E1^6/(q E5^6) (Ramanujan). Σ|B|q^M = (E5^5/E1)·U5(1/E^5)."""
import sympy as sp
u, v, Z, q = sp.symbols('u v Z q')
P = {-4: 1, -3: 456, -2: 9222, -1: 15433, 0: 11945, 1: -15433, 2: 9222, 3: -456, 4: 1}
f = sum(c*u**j for j, c in P.items())
# riduci in v: sottrai successivamente potenze di v = 1/u - u
rem = sp.expand(f); poly_v = 0
for d in range(4, -1, -1):
    c = sp.Poly(sp.expand(rem*u**4), u).coeff_monomial(u**(4+d)) if d > 0 else None
    if d == 0:
        poly_v += sp.simplify(rem); rem = 0; break
    # coefficiente di u^d in rem; v^d ha u^d con coefficiente (-1)^d
    cd = sp.Poly(sp.expand(rem*u**4), u).coeff_monomial(u**(4+d))
    k = cd*(-1)**d
    poly_v += k*v**d
    rem = sp.expand(rem - k*(1/u - u)**d)
print("Σ a_j u^j =", sp.expand(poly_v), " (in v = 1/u - u)")
assert sp.simplify(poly_v.subs(v, 1/u - u) - f) == 0
pz = sp.expand(poly_v.subs(v, 11 + Z))
print("in Z = E1^6/(q E5^6):", pz)
# |B|: (E5^5/E1)(E5^25/E1^30) q^4 Σ b_k Z^k = Σ b_k q^{4-k} E5^{30-6k}/E1^{31-6k}
pzP = sp.Poly(pz, Z)
print("Σ|B| q^M = Σ_k b_k q^(4-k) E5^(30-6k)/E1^(31-6k):")
for (k,), c in sorted(pzP.terms()):
    print(f"   k={k}: {c} = 5^{sp.multiplicity(5, c) if c else '-'}·{c // 5**sp.multiplicity(5, c) if c else 0}  ·q^{4-k}E5^{30-6*k}/E1^{31-6*k}")
