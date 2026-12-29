import Mathlib
/-! # Cranks modulo 5 and character sums

Section "Rank, crank, equidistribution" of the article: for a finite set `S` and `s : S → ℤ/5`, with `μ` a primitive
fifth root of unity in `ℂ`, the five classes `s⁻¹(v)` have the same size if and only if `∑_{x∈S} μ^{s(x)} = 0`,
because `1 + X + X² + X³ + X⁴` is the minimal polynomial of `μ` over `ℚ`. This is the passage from the vanishing
character sums of the model to the equidistribution. -/
namespace Pi

open Finset Polynomial

variable {μ : ℂ}

lemma geom5 (hμ : IsPrimitiveRoot μ 5) : 1 + μ + μ ^ 2 + μ ^ 3 + μ ^ 4 = 0 := by
  have h := hμ.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ, add_assoc] using h

lemma natDegree_minpoly5 (hμ : IsPrimitiveRoot μ 5) : (minpoly ℚ μ).natDegree = 4 := by
  rw [← cyclotomic_eq_minpoly_rat hμ (by norm_num), natDegree_cyclotomic, Nat.totient_prime (by norm_num)]

/-- Five rationals with `∑ N_v μ^v = 0` are all equal. -/
theorem eq_of_charSum (hμ : IsPrimitiveRoot μ 5) (N : ZMod 5 → ℚ)
    (h : ∑ v : ZMod 5, (N v : ℂ) * μ ^ v.val = 0) (v w : ZMod 5) : N v = N w := by
  set R : ℚ[X] := C (N 3 - N 4) * X ^ 3 + C (N 2 - N 4) * X ^ 2 + C (N 1 - N 4) * X + C (N 0 - N 4) with hR
  have hsum : ∑ v : ZMod 5, (N v : ℂ) * μ ^ v.val =
      N 0 + N 1 * μ + N 2 * μ ^ 2 + N 3 * μ ^ 3 + N 4 * μ ^ 4 := by
    change ∑ v : Fin 5, (N v : ℂ) * μ ^ (v : ℕ) = _
    rw [Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one, pow_one]
    rfl
  have hev : aeval μ R = 0 := by
    have g := geom5 hμ
    rw [hsum] at h
    simp only [hR, map_add, map_mul, aeval_C, aeval_X, map_pow, eq_ratCast, Rat.cast_sub]
    linear_combination h - (N 4 : ℂ) * g
  have hdeg : R.natDegree < (minpoly ℚ μ).natDegree := by
    rw [natDegree_minpoly5 hμ]
    exact lt_of_le_of_lt natDegree_cubic_le (by norm_num)
  have hR0 : R = 0 := eq_zero_of_dvd_of_natDegree_lt (minpoly.dvd ℚ μ hev) hdeg
  have c0 := congrArg (fun p : ℚ[X] => p.coeff 0) hR0
  have c1 := congrArg (fun p : ℚ[X] => p.coeff 1) hR0
  have c2 := congrArg (fun p : ℚ[X] => p.coeff 2) hR0
  have c3 := congrArg (fun p : ℚ[X] => p.coeff 3) hR0
  simp only [hR, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_zero] at c0 c1 c2 c3
  norm_num at c0 c1 c2 c3
  have key : ∀ u : ZMod 5, N u = N 4 := by
    intro u
    fin_cases u
    · exact sub_eq_zero.1 c0
    · exact sub_eq_zero.1 c1
    · exact sub_eq_zero.1 c2
    · exact sub_eq_zero.1 c3
    · rfl
  rw [key v, key w]

lemma charSum_fiberwise {X : Type*} (S : Finset X) (s : X → ZMod 5) :
    ∑ x ∈ S, μ ^ (s x).val = ∑ v : ZMod 5, (((S.filter (fun x => s x = v)).card : ℚ) : ℂ) * μ ^ v.val := by
  rw [← sum_fiberwise S s (fun x => μ ^ (s x).val)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2]), sum_const, nsmul_eq_mul]
  push_cast
  rfl

/-- **Crank criterion** (`⇐`): if `∑_{x∈S} μ^{s(x)} = 0`, the five classes of `s` have the same size. -/
theorem crank_of_charSum (hμ : IsPrimitiveRoot μ 5) {X : Type*} (S : Finset X) (s : X → ZMod 5)
    (h : ∑ x ∈ S, μ ^ (s x).val = 0) (v w : ZMod 5) :
    (S.filter (fun x => s x = v)).card = (S.filter (fun x => s x = w)).card := by
  rw [charSum_fiberwise] at h
  exact_mod_cast eq_of_charSum hμ (fun v => ((S.filter (fun x => s x = v)).card : ℚ)) h v w

/-- **Crank criterion** (`⇒`): if the five classes of `s` have the same size, `∑_{x∈S} μ^{s(x)} = 0`. -/
theorem charSum_of_crank (hμ : IsPrimitiveRoot μ 5) {X : Type*} (S : Finset X) (s : X → ZMod 5)
    (h : ∀ v w : ZMod 5, (S.filter (fun x => s x = v)).card = (S.filter (fun x => s x = w)).card) :
    ∑ x ∈ S, μ ^ (s x).val = 0 := by
  rw [charSum_fiberwise, sum_congr rfl (fun v _ => by rw [h v 0])]
  rw [← mul_sum]
  have g := geom5 hμ
  have e : ∑ v : ZMod 5, μ ^ v.val = 1 + μ + μ ^ 2 + μ ^ 3 + μ ^ 4 := by
    change ∑ v : Fin 5, μ ^ (v : ℕ) = _
    rw [Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
    rfl
  rw [e, g, mul_zero]

/-- The crank criterion as an equivalence, with `μ = exp(2πi/5)` and the article's `j = 1`. -/
theorem crank_iff_charSum {X : Type*} (S : Finset X) (s : X → ZMod 5) :
    (∀ v w : ZMod 5, (S.filter (fun x => s x = v)).card = (S.filter (fun x => s x = w)).card) ↔
      ∑ x ∈ S, Complex.exp (2 * Real.pi * Complex.I / 5) ^ (s x).val = 0 :=
  ⟨charSum_of_crank (Complex.isPrimitiveRoot_exp 5 (by norm_num)) S s,
    crank_of_charSum (Complex.isPrimitiveRoot_exp 5 (by norm_num)) S s⟩

end Pi
