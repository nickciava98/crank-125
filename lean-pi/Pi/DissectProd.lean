import Pi.Dissect
/-!
The 5-dissection of `(1 - ζ²)(x;x)(ζ²x;x)(ζ⁻²x;x)` for truncated products, coefficientwise:
`jtpz_coeff` (z = ζ², c = 1) and `jtp_coeff` (c = 25) joined with `dissect_theta`.
-/
namespace Triple
open Finset Polynomial

section
variable {R : Type*} [CommRing R]

lemma sg_natCast (j : ℕ) : (sg (j : ℤ) : R) = (-1) ^ j := by simp [sg, Int.negOnePow_def]

lemma pow_mod5 {ζ : R} (hζ : ζ ^ 5 = 1) (k : ℕ) : ζ ^ k = ζ ^ (k % 5) := by
  conv_lhs => rw [← Nat.div_add_mod k 5, pow_add, pow_mul, hζ, one_pow, one_mul]

lemma supp_F1 (ζ : R) (N : ℤ) (hN : 0 ≤ N) (n : ℕ) (hn : N + 1 ≤ n) :
    Function.support (F1 ζ N) ⊆ ↑(Icc (-(n : ℤ)) n) := by
  intro j hj
  simp only [Function.mem_support, F1, ne_eq, ite_eq_right_iff, not_forall] at hj
  obtain ⟨h, -⟩ := hj
  have := bound1 hN h
  simp only [coe_Icc, Set.mem_Icc]; omega

/-- Coefficients of the truncated `(1 - ζ²)(x;x)(ζ²x;x)(ζ⁻²x;x)` as the theta sum of `dissect_theta`. -/
theorem coeff_jtpz_F1 (ζ : R) (hζ : ζ ^ 5 = 1) (N n : ℕ) (hn : 2 * N + 2 ≤ n) :
    (∏ k ∈ range n, ((1 - Polynomial.C (ζ ^ 2) * X ^ (1 * k)) * (1 - Polynomial.C (ζ ^ 3) * X ^ (1 * (k + 1)))
      * (1 - X ^ (1 * (k + 1))) : R[X])).coeff N = ∑ᶠ j, F1 ζ N j := by
  rw [jtpz_coeff (ζ ^ 2) (ζ ^ 3) (by rw [← pow_add]; exact hζ) 1 le_rfl N n hn,
    finsum_eq_sum_of_support_subset _ (supp_F1 ζ N (by omega) n (by omega)), sum_Icc_split]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    have ht := two_tri j
    have hc : (1 * tri j = N) ↔ ((j : ℤ) * ((j : ℤ) - 1) = 2 * (N : ℤ)) := by
      constructor
      · intro h; rw [← ht]; push_cast; omega
      · intro h; have : (2 * (tri j : ℤ)) = 2 * N := by rw [ht, h]
        omega
    have ex : ((2 * (j : ℤ)) % 5).toNat = (2 * j) % 5 := by omega
    simp only [F1, W1, hc, ex, sg_natCast, ← pow_mul, ← pow_mod5 hζ]
  · refine sum_congr rfl fun i _ => ?_
    have ht := two_tri (i + 2)
    have hc : (1 * tri (i + 2) = N) ↔ ((-((i : ℤ) + 1)) * ((-((i : ℤ) + 1)) - 1) = 2 * (N : ℤ)) := by
      push_cast at ht
      constructor
      · intro h; have : (tri (i + 2) : ℤ) = N := by exact_mod_cast (by omega : tri (i + 2) = N)
        linear_combination -ht + 2 * this
      · intro h; have : (2 * (tri (i + 2) : ℤ)) = 2 * N := by linear_combination ht + h
        omega
    have ex : ((2 * (-((i : ℤ) + 1))) % 5).toNat = (3 * (i + 1)) % 5 := by omega
    have hs : (sg (-((i : ℤ) + 1)) : R) = (-1) ^ (i + 1) := by
      rw [sg_neg, show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring, sg_natCast]
    simp only [F1, W1, hc, ex, hs, ← pow_mul, ← pow_mod5 hζ]
end

/-- Truncated `f(-x^a, -x^{25-a}) = (x^a, x^{25-a}, x^25; x^25)_∞`. -/
noncomputable def P25 (a n : ℕ) : ℤ[X] :=
  ∏ k ∈ range n, ((1 - X ^ (a + 25 * k)) * (1 - X ^ ((25 - a) + 25 * k)) * (1 - X ^ (25 * (k + 1))))

theorem coeff_P25_g10 (N n : ℕ) (hn : 2 * N + 2 ≤ n) : (P25 10 n).coeff N = ∑ᶠ m, (g10 N m : ℤ) := by
  rw [P25, show 25 - 10 = 15 by rfl, jtp_coeff 10 15 25 rfl (by norm_num) (by norm_num) N n (by omega),
    finsum_eq_sum_of_support_subset (s := Icc (-(n : ℤ)) n) _ ((supp_g10 (R := ℤ) N (by omega)).trans
      (by intro m hm; simp only [coe_Icc, Set.mem_Icc] at hm ⊢; omega)), sum_Icc_split]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    have ht := two_tri j
    have hc : (10 * j + 25 * tri j = N) ↔ (25 * (j : ℤ) ^ 2 - 5 * j = 2 * (N : ℤ)) := by
      constructor
      · intro h; have : (10 * (j : ℤ) + 25 * tri j) = N := by exact_mod_cast h
        linear_combination 2 * this + (-25 : ℤ) * ht
      · intro h; have : (10 * (j : ℤ) + 25 * tri j) = N := by
          have h2 : (2 : ℤ) * (10 * j + 25 * tri j) = 2 * N := by linear_combination h + 25 * ht
          omega
        exact_mod_cast this
    simp only [g10, hc, sg_natCast]
  · refine sum_congr rfl fun i _ => ?_
    have ht := two_tri (i + 1)
    push_cast at ht
    have hc : (15 * (i + 1) + 25 * tri (i + 1) = N)
        ↔ (25 * (-((i : ℤ) + 1)) ^ 2 - 5 * (-((i : ℤ) + 1)) = 2 * (N : ℤ)) := by
      constructor
      · intro h; have : (15 * ((i : ℤ) + 1) + 25 * tri (i + 1)) = N := by exact_mod_cast h
        linear_combination 2 * this + (-25 : ℤ) * ht
      · intro h; have : (15 * ((i : ℤ) + 1) + 25 * tri (i + 1)) = N := by
          have h2 : (2 : ℤ) * (15 * ((i : ℤ) + 1) + 25 * tri (i + 1)) = 2 * N := by
            linear_combination h + 25 * ht
          omega
        exact_mod_cast this
    have hs : (sg (-((i : ℤ) + 1)) : ℤ) = (-1) ^ (i + 1) := by
      rw [sg_neg, show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring, sg_natCast]
    simp only [g10, hc, hs]

theorem coeff_P25_g5 (N n : ℕ) (hN : 1 ≤ N) (hn : 2 * N + 2 ≤ n) :
    (P25 5 n).coeff (N - 1) = ∑ᶠ m, (g5 N m : ℤ) := by
  rw [P25, show 25 - 5 = 20 by rfl, jtp_coeff 5 20 25 rfl (by norm_num) (by norm_num) (N - 1) n (by omega),
    finsum_eq_sum_of_support_subset (s := Icc (-(n : ℤ)) n) _ ((supp_g5 (R := ℤ) N (by omega)).trans
      (by intro m hm; simp only [coe_Icc, Set.mem_Icc] at hm ⊢; omega)), sum_Icc_split]
  have hN' : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    have ht := two_tri j
    have hc : (5 * j + 25 * tri j = N - 1) ↔ (25 * (j : ℤ) ^ 2 - 15 * j = 2 * ((N : ℤ) - 1)) := by
      constructor
      · intro h; have : (5 * (j : ℤ) + 25 * tri j) = N - 1 := by rw [← hN']; exact_mod_cast h
        linear_combination 2 * this + (-25 : ℤ) * ht
      · intro h; have : (5 * (j : ℤ) + 25 * tri j) = ((N - 1 : ℕ) : ℤ) := by
          have h2 : (2 : ℤ) * (5 * j + 25 * tri j) = 2 * (N - 1) := by linear_combination h + 25 * ht
          omega
        exact_mod_cast this
    simp only [g5, hc, sg_natCast]
  · refine sum_congr rfl fun i _ => ?_
    have ht := two_tri (i + 1)
    push_cast at ht
    have hc : (20 * (i + 1) + 25 * tri (i + 1) = N - 1)
        ↔ (25 * (-((i : ℤ) + 1)) ^ 2 - 15 * (-((i : ℤ) + 1)) = 2 * ((N : ℤ) - 1)) := by
      constructor
      · intro h; have : (20 * ((i : ℤ) + 1) + 25 * tri (i + 1)) = N - 1 := by rw [← hN']; exact_mod_cast h
        linear_combination 2 * this + (-25 : ℤ) * ht
      · intro h; have : (20 * ((i : ℤ) + 1) + 25 * tri (i + 1)) = ((N - 1 : ℕ) : ℤ) := by
          have h2 : (2 : ℤ) * (20 * ((i : ℤ) + 1) + 25 * tri (i + 1)) = 2 * (N - 1) := by
            linear_combination h + 25 * ht
          omega
        exact_mod_cast this
    have hs : (sg (-((i : ℤ) + 1)) : ℤ) = (-1) ^ (i + 1) := by
      rw [sg_neg, show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring, sg_natCast]
    simp only [g5, hc, hs]

section
variable {R : Type*} [CommRing R]

lemma cast_finsum_g10 (N : ℤ) (hN : 0 ≤ N) :
    (((∑ᶠ m, (g10 N m : ℤ)) : ℤ) : R) = ∑ᶠ m, (g10 N m : R) := by
  rw [finsum_eq_sum_of_support_subset _ (supp_g10 (R := ℤ) N hN),
    finsum_eq_sum_of_support_subset _ (supp_g10 (R := R) N hN), Int.cast_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [g10, sg]; split_ifs <;> simp

lemma cast_finsum_g5 (N : ℤ) (hN : 0 ≤ N) :
    (((∑ᶠ m, (g5 N m : ℤ)) : ℤ) : R) = ∑ᶠ m, (g5 N m : R) := by
  rw [finsum_eq_sum_of_support_subset _ (supp_g5 (R := ℤ) N hN),
    finsum_eq_sum_of_support_subset _ (supp_g5 (R := R) N hN), Int.cast_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [g5, sg]; split_ifs <;> simp

/-- **5-dissection of the truncated `(1 - ζ²)(x;x)(ζ²x;x)(ζ⁻²x;x)`**, for `ζ⁵ = 1`, coefficientwise:
for `1 ≤ N` and `n ≥ 2N + 2` its `N`-th coefficient is `(1 - ζ²)·[x^N] f(-x¹⁰,-x¹⁵) + (ζ⁴ - ζ³)·[x^{N-1}] f(-x⁵,-x²⁰)`
(truncated products `P25 10 n`, `P25 5 n`). -/
theorem dissect_prod (ζ : R) (hζ : ζ ^ 5 = 1) (N n : ℕ) (hN : 1 ≤ N) (hn : 2 * N + 2 ≤ n) :
    (∏ k ∈ range n, ((1 - Polynomial.C (ζ ^ 2) * X ^ (1 * k)) * (1 - Polynomial.C (ζ ^ 3) * X ^ (1 * (k + 1)))
      * (1 - X ^ (1 * (k + 1))) : R[X])).coeff N
      = (1 - ζ ^ 2) * (((P25 10 n).coeff N : ℤ) : R) + (ζ ^ 4 - ζ ^ 3) * (((P25 5 n).coeff (N - 1) : ℤ) : R) := by
  rw [coeff_jtpz_F1 ζ hζ N n hn, dissect_theta ζ N (by omega), coeff_P25_g10 N n hn,
    coeff_P25_g5 N n hN hn, cast_finsum_g10 N (by omega), cast_finsum_g5 N (by omega)]
end

section domain
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Truncation of `(x;x)_∞ (ζ²x;x)_∞ (ζ³x;x)_∞`. -/
noncomputable def Q3 (ζ : R) (n : ℕ) : R[X] :=
  ∏ k ∈ range n, ((1 - Polynomial.C (ζ ^ 2) * X ^ (k + 1)) * (1 - Polynomial.C (ζ ^ 3) * X ^ (k + 1)) * (1 - X ^ (k + 1)))

omit [IsDomain R] in
lemma shift_prod (ζ : R) (n : ℕ) :
    (∏ k ∈ range n, ((1 - Polynomial.C (ζ ^ 2) * X ^ (1 * k)) * (1 - Polynomial.C (ζ ^ 3) * X ^ (1 * (k + 1)))
      * (1 - X ^ (1 * (k + 1))) : R[X])) * (1 - Polynomial.C (ζ ^ 2) * X ^ n)
      = Polynomial.C (1 - ζ ^ 2) * Q3 ζ n := by
  simp only [one_mul, Q3, prod_mul_distrib]
  have h : (∏ k ∈ range n, (1 - Polynomial.C (ζ ^ 2) * X ^ k : R[X])) * (1 - Polynomial.C (ζ ^ 2) * X ^ n)
      = Polynomial.C (1 - ζ ^ 2) * ∏ k ∈ range n, (1 - Polynomial.C (ζ ^ 2) * X ^ (k + 1)) := by
    rw [← prod_range_succ (fun k => (1 - Polynomial.C (ζ ^ 2) * X ^ k : R[X])) n, prod_range_succ']
    simp only [pow_zero, mul_one, map_sub, map_one]; ring
  linear_combination (∏ k ∈ range n, (1 - Polynomial.C (ζ ^ 3) * X ^ (k + 1)) : R[X])
    * (∏ k ∈ range n, (1 - X ^ (k + 1)) : R[X]) * h

/-- **5-dissection of `(x;x)_∞(ζ²x;x)_∞(ζ⁻²x;x)_∞`** (truncated, coefficientwise), for `ζ⁵ = 1`, `ζ ≠ 1` in a domain:
`[x^N] = [x^N] f(-x¹⁰,-x¹⁵) + (ζ + ζ⁻¹)·[x^{N-1}] f(-x⁵,-x²⁰)`, with `ζ⁻¹ = ζ⁴`. -/
theorem dissect_Q3 (ζ : R) (hζ : ζ ^ 5 = 1) (h1 : ζ ≠ 1) (N n : ℕ) (hN : 1 ≤ N) (hn : 2 * N + 2 ≤ n) :
    (Q3 ζ n).coeff N = (((P25 10 n).coeff N : ℤ) : R) + (ζ + ζ ^ 4) * (((P25 5 n).coeff (N - 1) : ℤ) : R) := by
  have hd := dissect_prod ζ hζ N n hN hn
  set O : R[X] := ∏ k ∈ range n, ((1 - Polynomial.C (ζ ^ 2) * X ^ (1 * k))
    * (1 - Polynomial.C (ζ ^ 3) * X ^ (1 * (k + 1))) * (1 - X ^ (1 * (k + 1)))) with hO
  have hc := congrArg (fun p : R[X] => p.coeff N) (shift_prod ζ n)
  simp only [← hO] at hc
  rw [mul_sub, mul_one, coeff_sub, ← mul_assoc, coeff_mul_X_pow', if_neg (by omega), sub_zero, coeff_C_mul, hd] at hc
  set c10 : R := (((P25 10 n).coeff N : ℤ) : R)
  set c5 : R := (((P25 5 n).coeff (N - 1) : ℤ) : R)
  set cQ : R := (Q3 ζ n).coeff N
  have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0 := by linear_combination hζ
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h1)
  have hinv : (1 + ζ) * (-ζ - ζ ^ 3) = 1 := by linear_combination (-1 : R) * hsum
  have hz6 : ζ ^ 6 = ζ := by linear_combination ζ * hζ
  have key : (1 - ζ) * (cQ - (c10 + (ζ + ζ ^ 4) * c5)) = 0 := by
    linear_combination (ζ + ζ ^ 3) * hc - (1 - ζ) * (cQ - c10) * hinv + (1 - ζ) * c5 * hz6
  have h1' : (1 - ζ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left h1')
end domain
end Triple
