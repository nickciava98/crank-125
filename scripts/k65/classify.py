"""k65: forma dei superstiti della famiglia a (r1_filter_a.pkl). Su R₁ vale Σ i·m_i ≡ 0 (collana canonica), quindi il
vettore (1,2,3,4) sulle m è nullo. Si verifica che ogni superstite sia α·Q(c) + β·Σ i c_i + j·Q(m) + δ·Σ i m_i, con
α, j ∈ (ℤ/5)*, β, δ ∈ ℤ/5 e coefficienti nulli su n e k: cioè le 80 statistiche L_{α,j} + βΣ i c_i del giro 60."""
import pickle, itertools
S = pickle.load(open('r1_filter_a.pkl', 'rb'))
Q, I = (1, 4, 4, 1), (1, 2, 3, 4)
fam = {}
for al, be, j, de in itertools.product(range(1, 5), range(5), range(1, 5), range(5)):
    a = tuple((al * q + be * i) % 5 for q, i in zip(Q, I))
    b = (0, 0) + tuple((j * q + de * i) % 5 for q, i in zip(Q, I))
    fam[(a, b)] = (al, be, j)
got = {fam.get((tuple(a), tuple(b))) for a, b in S}
print(f"superstiti {len(S)}; tutti nella famiglia α·Q(c)+β·Σic+j·Q(m)+δ·Σim: {all((tuple(a), tuple(b)) in fam for a, b in S)}; "
      f"statistiche distinte (α, β, j): {len(got)}; con β = 0: {sum(1 for x in got if x and x[1] == 0)}")
