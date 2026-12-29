import Mathlib
/-!
Kronecker's double series in two formal variables, coefficientwise in `ℤ⟦X⟧` with `Q = X^c`.

`θ u = (-1)^u Q^{u(u-1)/2}` is the coefficient of `x^u` in `f(x) = Σ (-1)^u Q^{u(u-1)/2} x^u`, and `κ n m` the
coefficient of `x^n y^m` in `K(x,y) = Σ_{n,m ≥ 0} Q^{nm} x^n y^m - Σ_{n,m < 0} Q^{nm} x^n y^m`. `D j l` is the
coefficient of `x^j y^l` in `f(x) f(y) K(x,y)`. Main results: `D j l = 0` for `j ≠ l` (`D_offdiag`) and
`D j j = θ j · D 0 0` (`D_diag`), by the two functional equations `F(Qx,y) = F(x,Qy) = -(xy)⁻¹ F(x,y)`;
`D 0 0` is `Σ_s (s+1)(-1)^s Q^{s(s+1)/2}` (`D00_eq`).
Row 7, round 76 (17/12/2026).
-/
open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

namespace Kron

/-- `u(u-1)/2` for an integer `u`. -/
def tz (u : ℤ) : ℕ := (u * (u - 1) / 2).toNat

lemma two_tz (u : ℤ) : 2 * (tz u : ℤ) = u * (u - 1) := by
  have hev : 2 ∣ u * (u - 1) := by
    rcases Int.even_or_odd u with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (u - 1), by rw [hk]; ring⟩
    · exact ⟨u * k, by rw [hk]; ring⟩
  have hnn : 0 ≤ u * (u - 1) := by
    rcases le_or_gt u 0 with h | h
    · nlinarith
    · nlinarith
  obtain ⟨k, hk⟩ := hev
  have hk0 : 0 ≤ k := by omega
  unfold tz; rw [hk, Int.mul_ediv_cancel_left _ two_ne_zero, Int.toNat_of_nonneg hk0]

lemma tz_succ (u : ℤ) : (tz (u + 1) : ℤ) = tz u + u := by
  have h1 := two_tz (u + 1); have h2 := two_tz u
  have : 2 * (tz (u + 1) : ℤ) = 2 * (tz u + u) := by linear_combination h1 - h2
  linarith

lemma tz_one_sub (u : ℤ) : tz (1 - u) = tz u := by
  have h1 := two_tz (1 - u); have h2 := two_tz u
  have : (tz (1 - u) : ℤ) = tz u := by linarith
  exact_mod_cast this

lemma tz_ge (u : ℤ) : |u| ≤ tz u + 1 := by
  have h := two_tz u
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]; nlinarith
  · rw [abs_of_neg hu]; nlinarith

/-- `(-1)^u`. -/
noncomputable def sg (u : ℤ) : ℤ⟦X⟧ := (-1) ^ u.natAbs

lemma sg_succ (u : ℤ) : sg (u + 1) = -sg u := by
  unfold sg
  rcases Int.even_or_odd u with h | h
  · rw [(Int.natAbs_even.mpr h).neg_one_pow, (Int.natAbs_odd.mpr (h.add_one)).neg_one_pow]
  · rw [(Int.natAbs_odd.mpr h).neg_one_pow, (Int.natAbs_even.mpr (h.add_one)).neg_one_pow, neg_neg]

lemma sg_one_sub (u : ℤ) : sg (1 - u) = -sg u := by
  unfold sg
  rcases Int.even_or_odd u with h | h
  · have : Odd (1 - u) := by rw [Int.odd_sub']; simpa using h
    rw [(Int.natAbs_even.mpr h).neg_one_pow, (Int.natAbs_odd.mpr this).neg_one_pow]
  · have : Even (1 - u) := by rw [Int.even_sub']; simpa using h
    rw [(Int.natAbs_odd.mpr h).neg_one_pow, (Int.natAbs_even.mpr this).neg_one_pow, neg_neg]

lemma sg_neg (u : ℤ) : sg (-u) = sg u := by unfold sg; rw [Int.natAbs_neg]

lemma sg_add (u v : ℤ) : sg (u + v) = sg u * sg v := by
  unfold sg
  rcases Int.even_or_odd u with hu | hu <;> rcases Int.even_or_odd v with hv | hv
  · rw [(Int.natAbs_even.mpr hu).neg_one_pow, (Int.natAbs_even.mpr hv).neg_one_pow,
      (Int.natAbs_even.mpr (hu.add hv)).neg_one_pow]; ring
  · rw [(Int.natAbs_even.mpr hu).neg_one_pow, (Int.natAbs_odd.mpr hv).neg_one_pow,
      (Int.natAbs_odd.mpr (hu.add_odd hv)).neg_one_pow]; ring
  · rw [(Int.natAbs_odd.mpr hu).neg_one_pow, (Int.natAbs_even.mpr hv).neg_one_pow,
      (Int.natAbs_odd.mpr (hu.add_even hv)).neg_one_pow]; ring
  · rw [(Int.natAbs_odd.mpr hu).neg_one_pow, (Int.natAbs_odd.mpr hv).neg_one_pow,
      (Int.natAbs_even.mpr (hu.add_odd hv)).neg_one_pow]; ring

lemma sg_sq (u : ℤ) : sg u * sg u = 1 := by
  unfold sg; rw [← pow_add, ← two_mul, pow_mul]; simp

variable (c : ℕ)

/-- Coefficient of `x^u` in `f(x)`, with `Q = X^c`. -/
noncomputable def θ (u : ℤ) : ℤ⟦X⟧ := sg u * X ^ (c * tz u)

/-- Coefficient of `x^n y^m` in Kronecker's double series. -/
noncomputable def κ (n m : ℤ) : ℤ⟦X⟧ :=
  if 0 ≤ n ∧ 0 ≤ m then X ^ (c * (n * m).toNat) else if n < 0 ∧ m < 0 then -X ^ (c * (n * m).toNat) else 0

lemma κ_comm (n m : ℤ) : κ c n m = κ c m n := by
  unfold κ; rw [mul_comm n m]; simp only [and_comm]

/-- The coefficient of `x^j y^l` in `f(x) f(y) K(x,y)` is the sum of these. -/
noncomputable def term (j l : ℤ) (p : ℤ × ℤ) : ℤ⟦X⟧ := θ c (j - p.1) * θ c (l - p.2) * κ c p.1 p.2

noncomputable def D (j l : ℤ) : ℤ⟦X⟧ := ∑' p, term c j l p

section summ
variable {ι : Type*}

lemma summable_of_coeff {F : ι → ℤ⟦X⟧} (h : ∀ N, ∃ s : Finset ι, ∀ i ∉ s, coeff N (F i) = 0) : Summable F :=
  (WithPiTopology.summable_iff_summable_coeff ℤ).2 fun N => by
    obtain ⟨s, hs⟩ := h N; exact summable_of_ne_finset_zero hs

lemma coeff_tsum {F : ι → ℤ⟦X⟧} (hF : Summable F) (N : ℕ) : coeff N (∑' i, F i) = ∑' i, coeff N (F i) :=
  hF.map_tsum (coeff N) (WithPiTopology.continuous_coeff ℤ N)

end summ

variable {c}

lemma coeff_Xpow_mul_eq_zero {e N : ℕ} (h : N < e) (a : ℤ⟦X⟧) : coeff N (X ^ e * a) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

/-- Outside a box the coefficient of `X^N` of `X^{c·tz u} * a` vanishes. -/
lemma far {N : ℕ} (hc : 1 ≤ c) {u : ℤ} (hu : (N : ℤ) + 1 < |u|) (a : ℤ⟦X⟧) :
    coeff N (X ^ (c * tz u) * a) = 0 := by
  apply coeff_Xpow_mul_eq_zero
  have h := tz_ge u
  have : N < tz u := by omega
  nlinarith

lemma box_mem {N : ℕ} {j u : ℤ} (h : ¬ ((N : ℤ) + 1 < |j - u|)) : u ∈ Icc (j - N - 1) (j + N + 1) := by
  rw [mem_Icc]; constructor <;> [skip; skip] <;> cases abs_cases (j - u) <;> omega

lemma θ_summable (hc : 1 ≤ c) : Summable (θ c) := by
  refine summable_of_coeff fun N => ⟨Icc (-(N : ℤ) - 1) (N + 1), fun u hu => ?_⟩
  have hfar : (N : ℤ) + 1 < |u| := by
    by_contra h; apply hu; have := box_mem (j := 0) (u := -(-u)) (N := N) (by simpa using h)
    rw [mem_Icc] at this ⊢; omega
  rw [θ, mul_comm]; exact far hc hfar _

lemma θ_one_sub (u : ℤ) : θ c (1 - u) = -θ c u := by
  rw [θ, θ, sg_one_sub, tz_one_sub]; ring

/-- `f(1) = Σ_u θ u = 0`. -/
lemma tsum_θ : ∑' u, θ c u = 0 := by
  have e : ∑' u, θ c (1 - u) = ∑' u, θ c u :=
    (Equiv.subLeft (1 : ℤ)).tsum_eq (θ c)
  simp only [θ_one_sub, tsum_neg] at e
  have h2 : C (2 : ℤ) * ∑' u, θ c u = 0 := by
    rw [show C (2 : ℤ) = (2 : ℤ⟦X⟧) from map_ofNat C 2]; linear_combination -e
  ext N
  have := congrArg (coeff N) h2
  rw [coeff_C_mul, map_zero] at this
  rw [map_zero]; omega


lemma term_far (hc : 1 ≤ c) (j l : ℤ) (N : ℕ) (p : ℤ × ℤ)
    (hp : p ∉ Icc (j - N - 1) (j + N + 1) ×ˢ Icc (l - N - 1) (l + N + 1)) : coeff N (term c j l p) = 0 := by
  rw [mem_product, not_and_or] at hp
  unfold term θ
  rcases hp with h | h
  · have hf : (N : ℤ) + 1 < |j - p.1| := by by_contra h'; exact h (box_mem h')
    rw [show sg (j - p.1) * X ^ (c * tz (j - p.1)) * (sg (l - p.2) * X ^ (c * tz (l - p.2))) * κ c p.1 p.2
      = X ^ (c * tz (j - p.1)) * (sg (j - p.1) * (sg (l - p.2) * X ^ (c * tz (l - p.2))) * κ c p.1 p.2) by ring]
    exact far hc hf _
  · have hf : (N : ℤ) + 1 < |l - p.2| := by by_contra h'; exact h (box_mem h')
    rw [show sg (j - p.1) * X ^ (c * tz (j - p.1)) * (sg (l - p.2) * X ^ (c * tz (l - p.2))) * κ c p.1 p.2
      = X ^ (c * tz (l - p.2)) * (sg (j - p.1) * X ^ (c * tz (j - p.1)) * sg (l - p.2) * κ c p.1 p.2) by ring]
    exact far hc hf _

lemma term_summable (hc : 1 ≤ c) (j l : ℤ) : Summable (term c j l) :=
  summable_of_coeff fun N => ⟨_, term_far hc j l N⟩

lemma toNat_sub_toNat (j : ℤ) : ((j.toNat : ℕ) : ℤ) - ((-j).toNat : ℕ) = j := by omega

/-- The termwise form of `F(Qx, y) = -(xy)⁻¹ F(x, y)`. -/
lemma term_shift (j l n m : ℤ) :
    X ^ (c * (-j).toNat) * term c (j + 1) (l + 1) (n, m + 1)
      = -(X ^ (c * j.toNat) * term c j l (n, m))
        + (if m = -1 then X ^ (c * (-j).toNat) * θ c (j + 1 - n) * θ c (l + 1) else 0) := by
  have hj := toNat_sub_toNat j
  have hts := tz_succ (j - n)
  have hsg : sg (j + 1 - n) = -sg (j - n) := by rw [show j + 1 - n = (j - n) + 1 by ring, sg_succ]
  have htz : tz (j + 1 - n) = tz (j - n + 1) := by rw [show j + 1 - n = (j - n) + 1 by ring]
  unfold term θ κ
  simp only [show l + 1 - (m + 1) = l - m by ring]
  rcases le_or_gt 0 n with hn | hn
  · rcases le_or_gt 0 m with hm | hm
    · -- n ≥ 0, m ≥ 0
      have h1 : (((n * (m + 1)).toNat : ℕ) : ℤ) = n * m + n := by
        rw [Int.toNat_of_nonneg (by nlinarith)]; ring
      have h2 : (((n * m).toNat : ℕ) : ℤ) = n * m := Int.toNat_of_nonneg (by nlinarith)
      have hE : c * (-j).toNat + c * tz (j + 1 - n) + c * (n * (m + 1)).toNat
          = c * j.toNat + c * tz (j - n) + c * (n * m).toNat := by
        rw [htz]; zify; rw [hts, h1, h2]; linear_combination -(c : ℤ) * hj
      have hX : (X : ℤ⟦X⟧) ^ (c * (-j).toNat) * X ^ (c * tz (j + 1 - n)) * X ^ (c * (n * (m + 1)).toNat)
          = X ^ (c * j.toNat) * X ^ (c * tz (j - n)) * X ^ (c * (n * m).toNat) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, hE]
      rw [if_pos ⟨hn, by omega⟩, if_pos ⟨hn, hm⟩, if_neg (by omega), hsg]
      linear_combination (-(sg (j - n)) * (sg (l - m) * X ^ (c * tz (l - m)))) * hX
    · rcases eq_or_lt_of_le (show m ≤ -1 by omega) with hm1 | hm1
      · -- n ≥ 0, m = -1
        subst hm1
        rw [if_pos ⟨hn, by norm_num⟩, if_neg (by omega), if_neg (by omega), if_pos rfl]
        simp only [show n * (-1 + 1) = 0 by ring, Int.toNat_zero, mul_zero, pow_zero, mul_one, neg_zero, zero_add,
          show l - -1 = l + 1 by ring]
        ring
      · -- n ≥ 0, m ≤ -2
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring
  · rcases le_or_gt 0 m with hm | hm
    · -- n < 0, m ≥ 0
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    · rcases eq_or_lt_of_le (show m ≤ -1 by omega) with hm1 | hm1
      · -- n < 0, m = -1
        subst hm1
        simp only [show n * -1 = -n by ring, show l - -1 = l + 1 by ring]
        have h2 : ((((-n)).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
        have hE : c * (-j).toNat + c * tz (j + 1 - n) = c * j.toNat + c * tz (j - n) + c * (-n).toNat := by
          rw [htz]; zify; rw [hts, h2]; linear_combination -(c : ℤ) * hj
        have hX : (X : ℤ⟦X⟧) ^ (c * (-j).toNat) * X ^ (c * tz (j + 1 - n))
            = X ^ (c * j.toNat) * X ^ (c * tz (j - n)) * X ^ (c * (-n).toNat) := by
          rw [← pow_add, ← pow_add, ← pow_add, hE]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨hn, by norm_num⟩, if_pos trivial, hsg]
        linear_combination (sg (j - n) * (sg (l + 1) * X ^ (c * tz (l + 1)))) * hX
      · -- n < 0, m ≤ -2
        have h1 : (((n * (m + 1)).toNat : ℕ) : ℤ) = n * m + n := by
          rw [Int.toNat_of_nonneg (by nlinarith)]; ring
        have h2 : (((n * m).toNat : ℕ) : ℤ) = n * m := Int.toNat_of_nonneg (by nlinarith)
        have hE : c * (-j).toNat + c * tz (j + 1 - n) + c * (n * (m + 1)).toNat
            = c * j.toNat + c * tz (j - n) + c * (n * m).toNat := by
          rw [htz]; zify; rw [hts, h1, h2]; linear_combination -(c : ℤ) * hj
        have hX : (X : ℤ⟦X⟧) ^ (c * (-j).toNat) * X ^ (c * tz (j + 1 - n)) * X ^ (c * (n * (m + 1)).toNat)
            = X ^ (c * j.toNat) * X ^ (c * tz (j - n)) * X ^ (c * (n * m).toNat) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, hE]
        rw [if_neg (by omega), if_pos ⟨hn, by omega⟩, if_neg (by omega), if_pos ⟨hn, hm⟩, if_neg (by omega), hsg]
        linear_combination (sg (j - n) * (sg (l - m) * X ^ (c * tz (l - m)))) * hX


lemma θ_shift_summable (hc : 1 ≤ c) (a : ℤ) : Summable fun n => θ c (a - n) :=
  (Equiv.subLeft a).summable_iff.mpr (θ_summable hc)

lemma tsum_θ_shift (a : ℤ) : ∑' n, θ c (a - n) = 0 := by
  rw [show (fun n => θ c (a - n)) = fun n => θ c (Equiv.subLeft a n) from rfl, (Equiv.subLeft a).tsum_eq (θ c),
    tsum_θ]

/-- **`F(Qx, y) = -(xy)⁻¹ F(x, y)`**: `Q^{j⁻} D(j+1, l+1) = -Q^{j⁺} D(j, l)`. -/
theorem D_shift (hc : 1 ≤ c) (j l : ℤ) :
    X ^ (c * (-j).toNat) * D c (j + 1) (l + 1) = -(X ^ (c * j.toNat) * D c j l) := by
  set extra : ℤ × ℤ → ℤ⟦X⟧ := fun p =>
    if p.2 = -1 then X ^ (c * (-j).toNat) * θ c (j + 1 - p.1) * θ c (l + 1) else 0 with hextra_def
  have hg : Function.Injective (fun n : ℤ => (n, (-1 : ℤ))) := fun a b h => (Prod.mk.inj h).1
  have hzero : ∀ p ∉ Set.range (fun n : ℤ => (n, (-1 : ℤ))), extra p = 0 := by
    intro p hp
    have : p.2 ≠ -1 := fun h => hp ⟨p.1, by ext <;> simp [h]⟩
    simp [hextra_def, this]
  have hcomp : (extra ∘ fun n : ℤ => (n, (-1 : ℤ))) = fun n => X ^ (c * (-j).toNat) * θ c (l + 1) * θ c (j + 1 - n) := by
    funext n; simp only [Function.comp, hextra_def, if_pos rfl]; ring
  have hcs : Summable (extra ∘ fun n : ℤ => (n, (-1 : ℤ))) := by
    rw [hcomp]; exact (θ_shift_summable hc (j + 1)).mul_left _
  have hes : Summable extra := (hg.summable_iff hzero).mp hcs
  have hsum0 : ∑' p, extra p = 0 := by
    rw [← hg.tsum_eq (fun p hp => by by_contra h; exact hp (hzero p h))]
    rw [show (∑' n : ℤ, extra (n, -1)) = ∑' n, (extra ∘ fun n : ℤ => (n, (-1 : ℤ))) n from rfl, hcomp,
      Summable.tsum_mul_left _ (θ_shift_summable hc (j + 1)), tsum_θ_shift, mul_zero]
  let e : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.refl ℤ).prodCongr (Equiv.addRight 1)
  have hs := term_summable hc
  calc X ^ (c * (-j).toNat) * D c (j + 1) (l + 1)
      = ∑' p, X ^ (c * (-j).toNat) * term c (j + 1) (l + 1) p := ((hs _ _).tsum_mul_left _).symm
    _ = ∑' p, X ^ (c * (-j).toNat) * term c (j + 1) (l + 1) (e p) :=
        (e.tsum_eq (fun p => X ^ (c * (-j).toNat) * term c (j + 1) (l + 1) p)).symm
    _ = ∑' p, (-(X ^ (c * j.toNat) * term c j l p) + extra p) := tsum_congr fun p => term_shift j l p.1 p.2
    _ = -(X ^ (c * j.toNat) * D c j l) := by
        rw [Summable.tsum_add (((hs j l).mul_left _).neg) hes, tsum_neg, Summable.tsum_mul_left _ (hs j l), hsum0,
          add_zero]; rfl

lemma D_comm (j l : ℤ) : D c j l = D c l j := by
  unfold D
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq (term c l j)]
  refine tsum_congr fun p => ?_
  simp only [term, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, κ_comm c p.2 p.1]; ring

/-- **Off the diagonal the coefficients vanish.** -/
theorem D_offdiag (hc : 1 ≤ c) {j l : ℤ} (hjl : j ≠ l) : D c j l = 0 := by
  have h1 := D_shift hc j l
  have h2 := D_shift hc l j
  rw [D_comm (j + 1) (l + 1), D_comm j l] at h1
  have h3 : (X ^ (c * (-j).toNat) * X ^ (c * l.toNat) - X ^ (c * (-l).toNat) * X ^ (c * j.toNat) : ℤ⟦X⟧) * D c l j
      = 0 := by linear_combination X ^ (c * (-j).toNat) * h2 - X ^ (c * (-l).toNat) * h1
  rcases mul_eq_zero.mp h3 with h | h
  · exfalso
    rw [← pow_add, ← pow_add, sub_eq_zero] at h
    have hab : c * (-j).toNat + c * l.toNat = c * (-l).toNat + c * j.toNat := by
      have := congrArg (coeff (c * (-j).toNat + c * l.toNat)) h
      rw [coeff_X_pow, coeff_X_pow, if_pos rfl] at this
      by_contra hne; rw [if_neg hne] at this; exact one_ne_zero this
    have hj := toNat_sub_toNat j; have hl := toNat_sub_toNat l
    rw [← mul_add, ← mul_add] at hab
    have := Nat.eq_of_mul_eq_mul_left (by omega) hab
    omega
  · rw [D_comm]; exact h


lemma θ_succ (j : ℤ) : X ^ (c * (-j).toNat) * θ c (j + 1) = -(X ^ (c * j.toNat) * θ c j) := by
  have hj := toNat_sub_toNat j
  have hts := tz_succ j
  have hE : c * (-j).toNat + c * tz (j + 1) = c * j.toNat + c * tz j := by
    zify; rw [hts]; linear_combination -(c : ℤ) * hj
  unfold θ; rw [sg_succ]
  have hX : (X : ℤ⟦X⟧) ^ (c * (-j).toNat) * X ^ (c * tz (j + 1)) = X ^ (c * j.toNat) * X ^ (c * tz j) := by
    rw [← pow_add, ← pow_add, hE]
  linear_combination (-sg j) * hX

lemma Xpow_cancel {k : ℕ} {a b : ℤ⟦X⟧} (h : X ^ k * a = X ^ k * b) : a = b :=
  mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h

/-- **On the diagonal**, `D j j = θ j · D 0 0`. -/
theorem D_diag (hc : 1 ≤ c) (j : ℤ) : D c j j = θ c j * D c 0 0 := by
  have step : ∀ i : ℤ, (D c i i = θ c i * D c 0 0 ↔ D c (i + 1) (i + 1) = θ c (i + 1) * D c 0 0) := by
    intro i
    have h1 := D_shift hc i i
    have h2 := θ_succ (c := c) i
    constructor
    · intro h
      apply Xpow_cancel (k := c * (-i).toNat)
      linear_combination h1 - X ^ (c * i.toNat) * h - D c 0 0 * h2
    · intro h
      apply Xpow_cancel (k := c * i.toNat)
      linear_combination h1 - X ^ (c * (-i).toNat) * h - D c 0 0 * h2
  induction j using Int.induction_on with
  | zero => simp [θ, sg, tz]
  | succ i ih => exact (step i).mp ih
  | pred i ih => exact (step (-i - 1)).mpr (by rwa [show -(i : ℤ) - 1 + 1 = -i by ring])

/-- The Jacobi series `J = Σ_s (s+1) (-1)^s Q^{s(s+1)/2}` (`θ c (-s) = (-1)^s Q^{s(s+1)/2}`). -/
noncomputable def J (c : ℕ) : ℤ⟦X⟧ := ∑' s : ℤ, ((s + 1 : ℤ) : ℤ⟦X⟧) * θ c (-s)

/-- The number of `n` with `n, s - n ≥ 0`, minus the number with `n, s - n < 0`. -/
def ind (s n : ℤ) : ℤ := if 0 ≤ n ∧ 0 ≤ s - n then 1 else if n < 0 ∧ s - n < 0 then -1 else 0

lemma ind_succ (s n : ℤ) : ind (s + 1) n = ind s n + if n = s + 1 then 1 else 0 := by
  unfold ind; split_ifs <;> omega

lemma ind_zero (n : ℤ) : ind 0 n = if n = 0 then 1 else 0 := by
  unfold ind; split_ifs <;> omega

lemma ind_far (s n : ℤ) (h : n ∉ Icc (-|s|) |s|) : ind s n = 0 := by
  rw [mem_Icc] at h; unfold ind; split_ifs <;> cases abs_cases s <;> omega

lemma ind_summable (s : ℤ) : Summable fun n => ((ind s n : ℤ) : ℤ⟦X⟧) :=
  summable_of_ne_finset_zero (s := Icc (-|s|) |s|) fun n hn => by rw [ind_far s n hn, Int.cast_zero]

lemma tsum_ind (s : ℤ) : ∑' n, ((ind s n : ℤ) : ℤ⟦X⟧) = ((s + 1 : ℤ) : ℤ⟦X⟧) := by
  have hδ : ∀ a : ℤ, Summable (fun n : ℤ => (((if n = a then 1 else 0 : ℤ)) : ℤ⟦X⟧)) := fun a =>
    summable_of_ne_finset_zero (s := {a}) fun n hn => by
      rw [Finset.mem_singleton] at hn; simp [hn]
  have hδs : ∀ a : ℤ, ∑' n : ℤ, (((if n = a then 1 else 0 : ℤ)) : ℤ⟦X⟧) = 1 := fun a => by
    rw [tsum_eq_single a (fun n hn => by simp [hn])]; simp
  have step : ∀ s : ℤ, ∑' n, ((ind (s + 1) n : ℤ) : ℤ⟦X⟧) = ∑' n, ((ind s n : ℤ) : ℤ⟦X⟧) + 1 := fun s => by
    simp only [ind_succ, Int.cast_add]
    rw [Summable.tsum_add (ind_summable s) (hδ (s + 1)), hδs]
  induction s using Int.induction_on with
  | zero => simp only [ind_zero]; rw [hδs]; simp
  | succ i ih => rw [step, ih]; push_cast; ring
  | pred i ih =>
    have := step (-i - 1)
    rw [show -(i : ℤ) - 1 + 1 = -i by ring, ih] at this
    rw [show ((-(i : ℤ) - 1 + 1 : ℤ) : ℤ⟦X⟧) = ((-(i : ℤ) + 1 : ℤ) : ℤ⟦X⟧) - 1 by push_cast; ring, this]; ring

lemma term00_fiber (s n : ℤ) : term c 0 0 (n, s - n) = ((ind s n : ℤ) : ℤ⟦X⟧) * θ c (-s) := by
  have hsg : sg (0 - n) * sg (0 - (s - n)) = sg (-s) := by rw [← sg_add]; ring_nf
  have h2 := two_tz (0 - n); have h3 := two_tz (0 - (s - n)); have h4 := two_tz (-s)
  unfold term θ κ ind
  by_cases h1 : 0 ≤ n ∧ 0 ≤ s - n
  · have hp : (((n * (s - n)).toNat : ℕ) : ℤ) = n * (s - n) := Int.toNat_of_nonneg (by nlinarith)
    have hE : c * tz (0 - n) + c * tz (0 - (s - n)) + c * (n * (s - n)).toNat = c * tz (-s) := by
      have : (tz (0 - n) : ℤ) + tz (0 - (s - n)) + (n * (s - n)).toNat = tz (-s) := by
        rw [hp]; linarith
      have h' : tz (0 - n) + tz (0 - (s - n)) + (n * (s - n)).toNat = tz (-s) := by exact_mod_cast this
      rw [← mul_add, ← mul_add, h']
    rw [if_pos h1, if_pos h1, Int.cast_one, one_mul, ← hsg,
      show sg (0 - n) * X ^ (c * tz (0 - n)) * (sg (0 - (s - n)) * X ^ (c * tz (0 - (s - n))))
        * X ^ (c * (n * (s - n)).toNat) = sg (0 - n) * sg (0 - (s - n))
        * (X ^ (c * tz (0 - n)) * X ^ (c * tz (0 - (s - n))) * X ^ (c * (n * (s - n)).toNat)) by ring,
      ← pow_add, ← pow_add, hE]
  · rw [if_neg h1, if_neg h1]
    by_cases h5 : n < 0 ∧ s - n < 0
    · have hp : (((n * (s - n)).toNat : ℕ) : ℤ) = n * (s - n) := Int.toNat_of_nonneg (by nlinarith)
      have hE : c * tz (0 - n) + c * tz (0 - (s - n)) + c * (n * (s - n)).toNat = c * tz (-s) := by
        have : (tz (0 - n) : ℤ) + tz (0 - (s - n)) + (n * (s - n)).toNat = tz (-s) := by
          rw [hp]; linarith
        have h' : tz (0 - n) + tz (0 - (s - n)) + (n * (s - n)).toNat = tz (-s) := by exact_mod_cast this
        rw [← mul_add, ← mul_add, h']
      rw [if_pos h5, if_pos h5, ← hsg,
        show sg (0 - n) * X ^ (c * tz (0 - n)) * (sg (0 - (s - n)) * X ^ (c * tz (0 - (s - n))))
          * -X ^ (c * (n * (s - n)).toNat) = -(sg (0 - n) * sg (0 - (s - n))
          * (X ^ (c * tz (0 - n)) * X ^ (c * tz (0 - (s - n))) * X ^ (c * (n * (s - n)).toNat))) by ring,
        ← pow_add, ← pow_add, hE]
      push_cast; ring
    · rw [if_neg h5, if_neg h5]; simp

/-- **`D 0 0 = J`**: the constant term of `f(x) f(y) K(x,y)`. -/
theorem D00_eq (hc : 1 ≤ c) : D c 0 0 = J c := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun q => (q.2, q.1 - q.2), invFun := fun p => (p.1 + p.2, p.1),
      left_inv := fun q => by ext <;> simp, right_inv := fun p => by ext <;> simp }
  have hs : Summable (fun q => term c 0 0 (e q)) := e.summable_iff.mpr (term_summable hc 0 0)
  unfold D J
  rw [← e.tsum_eq, hs.tsum_prod]
  refine tsum_congr fun s => ?_
  show ∑' n, term c 0 0 (n, s - n) = _
  simp only [term00_fiber]
  rw [Summable.tsum_mul_right _ (ind_summable s), tsum_ind]


/-- **Kronecker's identity in two formal variables**: the coefficient of `x^j y^l` in `f(x) f(y) K(x,y)` is that of
`J · f(xy)`, i.e. `f(x) f(y) K(x, y) = J · f(xy)`. -/
theorem D_eq (hc : 1 ≤ c) (j l : ℤ) : D c j l = if j = l then θ c j * J c else 0 := by
  split_ifs with h
  · subst h; rw [D_diag hc, D00_eq hc]
  · exact D_offdiag hc h

end Kron
