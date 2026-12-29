import Pi.Final
import Pi.ThetaProd
/-! # Signed counts of 5-cores = ε · coefficients of a product of four Jacobi triple products

Union of `Pi.cores_eq_phiR` (Proposition Δ and the certificate of Theorem Π) with `Pi.theta_phiR_prod`
(the triple product, proved in `Pi.Triple`). Here `J a0 k K = X^{k a0²} · P(X^{40k})`, `P` the truncated
product `∏_{j<K} (1 - x^{a+5j})(1 - x^{5-a+5j})(1 - x^{5j+5})`, `a = 1` for `a0 = 3` and `a = 2` for `a0 = 1`. -/
namespace Pi

theorem cores_eq_prod (r : ℕ) (isH : Bool) (rels : List (V × ℤ)) (h : certOK r isH rels = true) (N : ℕ) :
    ∃ b0 b1 b2 b3 : ℕ, a0 r isH 0 = b0 ∧ a0 r isH 1 = b1 ∧ a0 r isH 2 = b2 ∧ a0 r isH 3 = b3 ∧
      ∑ m ∈ coreSet N r, wt (classes r isH).1 (classes r isH).2.1 (quad m)
        = (classes r isH).2.2
          * (J b0 1 (N + 1) * (J b1 1 (N + 1) * (J b2 1 (N + 1) * J b3 5 (N + 1)))).coeff N := by
  obtain ⟨b0, b1, b2, b3, e0, e1, e2, e3, hθ⟩ := theta_phiR_prod r isH N
  exact ⟨b0, b1, b2, b3, e0, e1, e2, e3, by rw [cores_eq_phiR r isH rels h N, hθ]⟩

theorem cores_eq_prod_0H (N : ℕ) : type_of% (cores_eq_prod 0 true rels0H cert0H N) := cores_eq_prod 0 true rels0H cert0H N
theorem cores_eq_prod_0G (N : ℕ) : type_of% (cores_eq_prod 0 false rels0G cert0G N) := cores_eq_prod 0 false rels0G cert0G N
theorem cores_eq_prod_1H (N : ℕ) : type_of% (cores_eq_prod 1 true rels1H cert1H N) := cores_eq_prod 1 true rels1H cert1H N
theorem cores_eq_prod_1G (N : ℕ) : type_of% (cores_eq_prod 1 false rels1G cert1G N) := cores_eq_prod 1 false rels1G cert1G N
theorem cores_eq_prod_2H (N : ℕ) : type_of% (cores_eq_prod 2 true rels2H cert2H N) := cores_eq_prod 2 true rels2H cert2H N
theorem cores_eq_prod_2G (N : ℕ) : type_of% (cores_eq_prod 2 false rels2G cert2G N) := cores_eq_prod 2 false rels2G cert2G N
theorem cores_eq_prod_3H (N : ℕ) : type_of% (cores_eq_prod 3 true rels3H cert3H N) := cores_eq_prod 3 true rels3H cert3H N
theorem cores_eq_prod_3G (N : ℕ) : type_of% (cores_eq_prod 3 false rels3G cert3G N) := cores_eq_prod 3 false rels3G cert3G N


open Polynomial

/-! ## The four factors with explicit shifts and scale (`x = X^40`)

`P5 1 K` and `P5 2 K` are the truncations of `f(-x,-x⁴) = (x,x⁴,x⁵;x⁵)_∞` and `f(-x²,-x³) = (x²,x³,x⁵;x⁵)_∞`.
Hence the product of the four factors of identity `(r, H)` is `X^{8(r+1)}` times
`expand 40 (P5 1 K ^ r * P5 2 K ^ (3 - r) * expand 5 (P5 2 K))`, and for `(r, G)` it is `X^{8(r+1)+40}` times the same
with `P5 1 K` in the last factor. The identification of these infinite products with the eta quotients
`E(x⁵)/G(x)`, `E(x⁵)/H(x)`, `E(x²⁵)/H(x⁵)`, `E(x²⁵)/G(x⁵)` (`G`, `H` as products) is the definition of `G`, `H`
and is not formalized (no infinite products are used here). -/

lemma J31 (K : ℕ) : J 3 1 K = X ^ 9 * expand ℤ 40 (P5 1 K) := by simp [J, aOf]
lemma J11 (K : ℕ) : J 1 1 K = X ^ 1 * expand ℤ 40 (P5 2 K) := by simp [J, aOf]
lemma J15 (K : ℕ) : J 1 5 K = X ^ 5 * expand ℤ 40 (expand ℤ 5 (P5 2 K)) := by
  simp only [J, aOf]; rw [← expand_mul]; norm_num
lemma J35 (K : ℕ) : J 3 5 K = X ^ 45 * expand ℤ 40 (expand ℤ 5 (P5 1 K)) := by
  simp only [J, aOf]; rw [← expand_mul]; norm_num

/-- Identity `(0, H)` written out: the product is `X^8 · (f(-x²,-x³)³ f(-x¹⁰,-x¹⁵))(x = X^40)`, truncated. -/
lemma prodJ_0H (K : ℕ) :
    J 1 1 K * (J 1 1 K * (J 1 1 K * J 1 5 K))
      = X ^ 8 * expand ℤ 40 (P5 2 K ^ 3 * expand ℤ 5 (P5 2 K)) := by
  rw [J11, J15, map_mul, map_pow]; ring

/-- Identity `(3, G)` written out: `X^{72} · (f(-x,-x⁴)³ f(-x⁵,-x²⁰))(x = X^40)`, truncated. -/
lemma prodJ_3G (K : ℕ) :
    J 3 1 K * (J 3 1 K * (J 3 1 K * J 3 5 K))
      = X ^ 72 * expand ℤ 40 (P5 1 K ^ 3 * expand ℤ 5 (P5 1 K)) := by
  rw [J31, J35, map_mul, map_pow]; ring

end Pi
