import Pi.Triple
/-!
Jacobi triple product with `z` a unit of the coefficient ring (for `z` a root of unity), in `R[X]`,
coefficientwise. Same route as `Pi/Triple.lean`; the limit step needs no cancellation.
-/
namespace Triple
open Finset

variable {R : Type*} [CommRing R]

lemma gauss_qp_tail (q : R) : ∀ n m, m ≤ n →
    gauss q n m * qp q m = ∏ k ∈ range m, (1 - q ^ (n - m + 1 + k))
  | n, 0, _ => by simp [gauss_zero_right, qp]
  | 0, m + 1, h => by omega
  | n + 1, m + 1, h => by
    rcases Nat.lt_or_ge m n with hmn | hmn
    · obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
      have h1 := gauss_qp_tail q (m + d + 1) m (by omega)
      have h2 := gauss_qp_tail q (m + d + 1) (m + 1) (by omega)
      rw [show m + d + 1 - m + 1 = d + 2 by omega] at h1
      rw [show m + d + 1 - (m + 1) + 1 = d + 1 by omega, prod_range_succ'] at h2
      rw [show m + d + 1 + 1 - (m + 1) + 1 = d + 2 by omega, gauss_succ, qp_succ q m, prod_range_succ]
      rw [qp_succ q m] at h2
      have e : ∀ k, d + 1 + (k + 1) = d + 2 + k := fun k => by ring
      simp only [e] at h2
      rw [show d + 2 + m = m + d + 1 + 1 by ring]
      linear_combination (1 - q ^ (m + 1)) * h1 + q ^ (m + 1) * h2
    · have : m = n := by omega
      subst this
      rw [gauss_self, one_mul, show m + 1 - (m + 1) + 1 = 1 by omega]
      unfold qp; refine prod_congr rfl fun k _ => ?_; ring_nf

lemma gq_dvd_low (q : R) (n m : ℕ) (hm : m ≤ n) :
    q ^ (m + 1) ∣ gauss q (2 * n) m * qp q n - 1 := by
  have ht := gauss_qp_tail q (2 * n) m (by omega)
  obtain ⟨r1, hr1⟩ := tail_dvd q (2 * n - m) m
  obtain ⟨r2, hr2⟩ := qp_sub_dvd q hm
  obtain ⟨t, ht'⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ 2 * n - m + 1 by omega)
  rw [← ht, ht', pow_add] at hr1
  exact ⟨gauss q (2 * n) m * r2 + q ^ t * r1, by linear_combination gauss q (2 * n) m * hr2 + hr1⟩

lemma gq_dvd_high (q : R) (n j : ℕ) (hj : j ≤ n) :
    q ^ (n - j + 1) ∣ gauss q (2 * n) (n + j) * qp q n - 1 := by
  have ht := gauss_qp_tail q (2 * n) (n + j) (by omega)
  rw [show 2 * n - (n + j) = n - j by omega] at ht
  obtain ⟨r1, hr1⟩ := tail_dvd q (n - j) (n + j)
  obtain ⟨r2, hr2⟩ := qp_sub_dvd q (show n ≤ n + j by omega)
  obtain ⟨t, ht'⟩ := Nat.exists_eq_add_of_le (show n - j + 1 ≤ n + 1 by omega)
  rw [← ht] at hr1
  rw [ht', pow_add] at hr2
  exact ⟨r1 - gauss q (2 * n) (n + j) * q ^ t * r2, by
    linear_combination hr1 - gauss q (2 * n) (n + j) * hr2⟩

open LaurentPolynomial

section
variable (z w : R) (hzw : z * w = 1) (c : ℕ)
include hzw

lemma left_part_z (n : ℕ) :
    (T ((c * tri (n + 1) : ℕ) : ℤ) : R[T;T⁻¹]) * C w ^ n
        * ∏ k ∈ range n, (1 - C z * T (-((c : ℤ) * ((k : ℤ) + 1))))
      = (-1) ^ n * ∏ k ∈ range n, (1 - C w * T ((c * (k + 1) : ℕ) : ℤ)) := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ]
    have hsplit : (T ((c * tri (n + 1 + 1) : ℕ) : ℤ) : R[T;T⁻¹])
        = T ((c * tri (n + 1) : ℕ) : ℤ) * T ((c * (n + 1) : ℕ) : ℤ) := by
      rw [← T_add]; congr 1; simp only [tri]; push_cast; ring
    have hkey : (T ((c * (n + 1) : ℕ) : ℤ) : R[T;T⁻¹]) * C w * (1 - C z * T (-((c : ℤ) * ((n : ℤ) + 1))))
        = -(1 - C w * T ((c * (n + 1) : ℕ) : ℤ)) := by
      have hT : (T ((c * (n + 1) : ℕ) : ℤ) : R[T;T⁻¹]) * T (-((c : ℤ) * ((n : ℤ) + 1))) = 1 := by
        rw [← T_add]; push_cast; simp
      have hC : (C w : R[T;T⁻¹]) * C z = 1 := by rw [← map_mul, mul_comm, hzw, map_one]
      linear_combination (-(C w * C z)) * hT - hC
    rw [hsplit, pow_succ, pow_succ]
    have h2 := congrArg₂ (· * ·) ih hkey
    linear_combination h2

omit hzw in
lemma expz_pos (n j : ℕ) :
    ((c * tri (n + 1) : ℕ) : ℤ) + ((tri (n + j) : ℕ) : ℤ) * c + ((n + j : ℕ) : ℤ) * (-((c : ℤ) * n))
      = ((c * tri j : ℕ) : ℤ) := by
  have h1 := two_tri (n + 1); have h2 := two_tri (n + j); have h3 := two_tri j
  push_cast at *
  have : (2 : ℤ) * (c * tri (n + 1) + tri (n + j) * c + (n + j) * (-(c * n))) = 2 * (c * tri j) := by
    linear_combination c * h1 + c * h2 - c * h3
  exact mul_left_cancel₀ two_ne_zero this

omit hzw in
lemma expz_neg (d i : ℕ) :
    ((c * tri (d + i + 1 + 1) : ℕ) : ℤ) + ((tri d : ℕ) : ℤ) * c + ((d : ℕ) : ℤ) * (-((c : ℤ) * ((d + i + 1 : ℕ) : ℤ)))
      = ((c * tri (i + 2) : ℕ) : ℤ) := by
  have h1 := two_tri (d + i + 1 + 1); have h2 := two_tri d; have h3 := two_tri (i + 2)
  push_cast at *
  have : (2 : ℤ) * (c * tri (d + i + 1 + 1) + tri d * c + d * (-(c * (d + i + 1)))) = 2 * (c * tri (i + 2)) := by
    linear_combination c * h1 + c * h2 - c * h3
  exact mul_left_cancel₀ two_ne_zero this

omit hzw in
lemma Cpow_mul_Cpow (n j : ℕ) (h : z * w = 1) :
    (C w : R[T;T⁻¹]) ^ n * C z ^ (n + j) = C z ^ j := by
  rw [pow_add, ← mul_assoc, ← mul_pow, ← map_mul, mul_comm w z, h, map_one, one_pow, one_mul]

lemma termPos_z (n j : ℕ) :
    (T ((c * tri (n + 1) : ℕ) : ℤ) : R[T;T⁻¹]) * C w ^ n
        * ((T (c : ℤ)) ^ tri (n + j) * gauss (T (c : ℤ)) (2 * n) (n + j) * (-(C z * T (-((c : ℤ) * n)))) ^ (n + j))
      = (-1) ^ n * ((-1) ^ j * C z ^ j * T ((c * tri j : ℕ) : ℤ) * gauss (T (c : ℤ)) (2 * n) (n + j)) := by
  rw [neg_pow, mul_pow, T_pow, T_pow]
  have h := expz_pos c n j
  have hC := Cpow_mul_Cpow z w n j hzw
  calc _ = (-1) ^ (n + j) * (C w ^ n * C z ^ (n + j)) * (T ((c * tri (n + 1) : ℕ) : ℤ) * T (((tri (n + j) : ℕ) : ℤ) * c)
        * T (((n + j : ℕ) : ℤ) * (-((c : ℤ) * n)))) * gauss (T (c : ℤ) : R[T;T⁻¹]) (2 * n) (n + j) := by ring
    _ = _ := by rw [← T_add, ← T_add, h, hC, pow_add]; ring

lemma termNeg_z (n i : ℕ) (hi : i < n) :
    (T ((c * tri (n + 1) : ℕ) : ℤ) : R[T;T⁻¹]) * C w ^ n
        * ((T (c : ℤ)) ^ tri (n - 1 - i) * gauss (T (c : ℤ)) (2 * n) (n - 1 - i)
          * (-(C z * T (-((c : ℤ) * n)))) ^ (n - 1 - i))
      = (-1) ^ n * ((-1) ^ (i + 1) * C w ^ (i + 1) * T ((c * tri (i + 2) : ℕ) : ℤ)
          * gauss (T (c : ℤ)) (2 * n) (n - 1 - i)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + i + 1 := ⟨n - i - 1, by omega⟩
  rw [show d + i + 1 - 1 - i = d by omega]
  rw [neg_pow, mul_pow, T_pow, T_pow]
  have h := expz_neg c d i
  have hC : (C w : R[T;T⁻¹]) ^ (d + i + 1) * C z ^ d = C w ^ (i + 1) := by
    have := Cpow_mul_Cpow w z d (i + 1) (by rw [mul_comm]; exact hzw)
    rw [show d + i + 1 = d + (i + 1) by ring, mul_comm]; exact this
  have hs : ((-1 : R[T;T⁻¹])) ^ d = (-1) ^ (d + i + 1) * (-1) ^ (i + 1) := by
    rw [← pow_add, show d + i + 1 + (i + 1) = d + 2 * (i + 1) by ring, pow_add, pow_mul]; simp
  calc _ = (-1) ^ d * (C w ^ (d + i + 1) * C z ^ d) * (T ((c * tri (d + i + 1 + 1) : ℕ) : ℤ) * T (((tri d : ℕ) : ℤ) * c)
        * T (((d : ℕ) : ℤ) * (-((c : ℤ) * ((d + i + 1 : ℕ) : ℤ))))) * gauss (T (c : ℤ) : R[T;T⁻¹]) (2 * (d + i + 1)) d := by
          push_cast; ring
    _ = _ := by rw [← T_add, ← T_add, h, hC, hs]; ring

omit hzw in
lemma toL_gauss_R (n m : ℕ) :
    Polynomial.toLaurent (gauss (Polynomial.X ^ c : Polynomial R) n m) = gauss (T (c : ℤ) : R[T;T⁻¹]) n m := by
  rw [map_gauss, Polynomial.toLaurent_X_pow]

open Polynomial in
/-- **Finite Jacobi triple product** with `z` a unit (`z w = 1`), `q = X^c`. -/
theorem finite_jtp_z (n : ℕ) :
    ∏ k ∈ range n, ((1 - Polynomial.C z * X ^ (c * k)) * (1 - Polynomial.C w * X ^ (c * (k + 1))) : R[X])
      = ∑ j ∈ range (n + 1), (-1) ^ j * Polynomial.C z ^ j * X ^ (c * tri j) * gauss (X ^ c) (2 * n) (n + j)
        + ∑ i ∈ range n, (-1) ^ (i + 1) * Polynomial.C w ^ (i + 1) * X ^ (c * tri (i + 2))
            * gauss (X ^ c) (2 * n) (n - 1 - i) := by
  have hC := cauchy (T (c : ℤ) : R[T;T⁻¹]) (2 * n) (-(LaurentPolynomial.C z * T (-((c : ℤ) * n))))
  have hC2 := congrArg (fun y => (T ((c * tri (n + 1) : ℕ) : ℤ) : R[T;T⁻¹]) * LaurentPolynomial.C w ^ n * y) hC
  have e1 : ∏ k ∈ range n, (1 + -(LaurentPolynomial.C z * T (-((c : ℤ) * n))) * T (c : ℤ) ^ k : R[T;T⁻¹])
      = ∏ k ∈ range n, (1 - LaurentPolynomial.C z * T (-((c : ℤ) * ((k : ℤ) + 1)))) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    rw [T_pow, neg_mul, mul_assoc, ← T_add, ← sub_eq_add_neg]
    congr 3
    have hcast : ((n - 1 - k : ℕ) : ℤ) = n - 1 - k := by omega
    rw [hcast]; ring
  have e2 : ∏ k ∈ range n, (1 + -(LaurentPolynomial.C z * T (-((c : ℤ) * n))) * T (c : ℤ) ^ (n + k) : R[T;T⁻¹])
      = ∏ k ∈ range n, (1 - LaurentPolynomial.C z * T ((c * k : ℕ) : ℤ)) := by
    refine prod_congr rfl fun k _ => ?_
    rw [T_pow, neg_mul, mul_assoc, ← T_add, ← sub_eq_add_neg]
    congr 3; push_cast; ring
  rw [two_mul, prod_range_add, e1, e2, ← mul_assoc, left_part_z z w hzw c n] at hC2
  rw [show n + n + 1 = n + (n + 1) by ring, sum_range_add, mul_add, mul_sum, mul_sum,
    ← sum_range_reflect] at hC2
  have hneg : ∀ i ∈ range n, (T ((c * tri (n + 1) : ℕ) : ℤ) : R[T;T⁻¹]) * LaurentPolynomial.C w ^ n
      * ((T (c : ℤ)) ^ tri (n - 1 - i) * gauss (T (c : ℤ)) (n + n) (n - 1 - i)
        * (-(LaurentPolynomial.C z * T (-((c : ℤ) * n)))) ^ (n - 1 - i))
      = (-1) ^ n * ((-1) ^ (i + 1) * LaurentPolynomial.C w ^ (i + 1) * T ((c * tri (i + 2) : ℕ) : ℤ)
          * gauss (T (c : ℤ)) (2 * n) (n - 1 - i)) := fun i hi => by
    rw [← two_mul]; exact termNeg_z z w hzw c n i (mem_range.mp hi)
  have hpos : ∀ j ∈ range (n + 1), (T ((c * tri (n + 1) : ℕ) : ℤ) : R[T;T⁻¹]) * LaurentPolynomial.C w ^ n
      * ((T (c : ℤ)) ^ tri (n + j) * gauss (T (c : ℤ)) (n + n) (n + j)
        * (-(LaurentPolynomial.C z * T (-((c : ℤ) * n)))) ^ (n + j))
      = (-1) ^ n * ((-1) ^ j * LaurentPolynomial.C z ^ j * T ((c * tri j : ℕ) : ℤ)
          * gauss (T (c : ℤ)) (2 * n) (n + j)) :=
    fun j _ => by rw [← two_mul]; exact termPos_z z w hzw c n j
  rw [sum_congr rfl hneg, sum_congr rfl hpos, ← mul_sum, ← mul_sum, ← mul_add] at hC2
  apply Polynomial.toLaurent_injective
  have hs : ((-1 : R[T;T⁻¹])) ^ n * (-1) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  simp only [map_prod, map_mul, map_sub, map_one, map_add, map_sum, map_pow, map_neg,
    Polynomial.toLaurent_X, Polynomial.toLaurent_C, T_pow, mul_one, toL_gauss_R]
  rw [prod_mul_distrib]
  have := congrArg (fun y => ((-1 : R[T;T⁻¹])) ^ n * y) hC2
  simp only [← mul_assoc, hs, one_mul] at this
  linear_combination this
end

section limitZ
open Polynomial

lemma tri_ge (j : ℕ) : j ≤ tri j + 1 := by
  induction j with
  | zero => simp [tri]
  | succ j ih => simp only [tri]; omega

lemma term_coeff_R (e K N : ℕ) (s : R) (h : R[X]) (hK : X ^ K ∣ h - 1) (hfar : e ≤ N → N < e + K) :
    (Polynomial.C s * (X ^ e * h)).coeff N = if e = N then s else 0 := by
  rw [coeff_C_mul]
  by_cases he : e ≤ N
  · have hd : X ^ (e + K) ∣ X ^ e * (h - 1) := by rw [pow_add]; exact mul_dvd_mul_left _ hK
    have h0 := (X_pow_dvd_iff.mp hd) N (hfar he)
    have : X ^ e * h = X ^ e + X ^ e * (h - 1) := by ring
    rw [this, coeff_add, h0, add_zero, coeff_X_pow]
    split_ifs <;> first | omega | simp
  · rw [coeff_X_pow_mul']; split_ifs <;> first | omega | simp

variable (z w : R) (hzw : z * w = 1) (c : ℕ)
include hzw

/-- **Jacobi triple product with `z` a unit**, coefficientwise: for `n ≥ 2N + 2`, the coefficient of `X^N` in
`∏_{k<n} (1 - z X^{ck})(1 - z⁻¹ X^{c(k+1)})(1 - X^{c(k+1)})` is `Σ_{j ∈ ℤ, c j(j-1)/2 = N} (-1)^j z^j`
(`j ≥ 0`: exponent `c·tri j`; `j = -(i+1)`: `c·tri (i+2)`, weight `(-1)^{i+1} w^{i+1}`). -/
theorem jtpz_coeff (hc : 1 ≤ c) (N n : ℕ) (hn : 2 * N + 2 ≤ n) :
    (∏ k ∈ range n, ((1 - Polynomial.C z * X ^ (c * k)) * (1 - Polynomial.C w * X ^ (c * (k + 1)))
      * (1 - X ^ (c * (k + 1))) : R[X])).coeff N
      = ∑ j ∈ range (n + 1), (if c * tri j = N then (-1) ^ j * z ^ j else 0)
        + ∑ i ∈ range n, (if c * tri (i + 2) = N then (-1) ^ (i + 1) * w ^ (i + 1) else 0) := by
  have hq : ∏ k ∈ range n, (1 - X ^ (c * (k + 1)) : R[X]) = qp (X ^ c) n := by
    unfold qp; refine prod_congr rfl fun k _ => ?_; rw [← pow_mul]
  rw [prod_mul_distrib, hq, finite_jtp_z z w hzw c n, add_mul, sum_mul, sum_mul, coeff_add,
    finsetSum_coeff, finsetSum_coeff]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    have hform : (-1 : R[X]) ^ j * Polynomial.C z ^ j * X ^ (c * tri j) * gauss (X ^ c) (2 * n) (n + j)
        * qp (X ^ c) n = Polynomial.C ((-1) ^ j * z ^ j) * (X ^ (c * tri j)
          * (gauss (X ^ c) (2 * n) (n + j) * qp (X ^ c) n)) := by
      rw [map_mul, map_pow, map_pow, map_neg, map_one]; ring
    rw [hform]
    by_cases hjN : j ≤ N + 1
    · have hd := gq_dvd_high (X ^ c : R[X]) n j (by omega)
      rw [← pow_mul] at hd
      apply term_coeff_R _ _ _ _ _ hd
      intro _
      have : n - j + 1 ≤ c * (n - j + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · apply term_coeff_R _ 0 _ _ _ (by simp)
      intro he; exfalso
      have := tri_ge j
      have : tri j ≤ c * tri j := Nat.le_mul_of_pos_left _ (by omega)
      omega
  · refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    have hform : (-1 : R[X]) ^ (i + 1) * Polynomial.C w ^ (i + 1) * X ^ (c * tri (i + 2))
          * gauss (X ^ c) (2 * n) (n - 1 - i) * qp (X ^ c) n
        = Polynomial.C ((-1) ^ (i + 1) * w ^ (i + 1)) * (X ^ (c * tri (i + 2))
          * (gauss (X ^ c) (2 * n) (n - 1 - i) * qp (X ^ c) n)) := by
      rw [map_mul, map_pow, map_pow, map_neg, map_one]; ring
    rw [hform]
    by_cases hiN : i + 1 ≤ N
    · have hd := gq_dvd_low (X ^ c : R[X]) n (n - 1 - i) (by omega)
      rw [← pow_mul] at hd
      apply term_coeff_R _ _ _ _ _ hd
      intro _
      have : n - 1 - i + 1 ≤ c * (n - 1 - i + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · apply term_coeff_R _ 0 _ _ _ (by simp)
      intro he; exfalso
      have := tri_ge (i + 2)
      have : tri (i + 2) ≤ c * tri (i + 2) := Nat.le_mul_of_pos_left _ (by omega)
      omega

end limitZ
end Triple
