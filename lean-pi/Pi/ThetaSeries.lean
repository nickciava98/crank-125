import Pi.ThetaProd
import Pi.DissectGH
/-!
The truncated Jacobi products of `ThetaProd` as formal power series: `f(-x,-x⁴)·G(x) = (x⁵;x⁵)_∞`,
`f(-x²,-x³)·H(x) = (x⁵;x⁵)_∞`, and the theta coefficients of `φ_R` as coefficients of a product of four series.
-/
namespace Pi
open Finset Polynomial Triple

lemma stab_P5 (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 4) : Stab (P5 a) := by
  unfold P5
  exact Stab.prod fun k => dvd_mul_sub_one (dvd_mul_sub_one (dvd_factor1 (by omega)) (dvd_factor1 (by omega)))
    (dvd_factor1 (by omega))

/-- Truncation of `∏_{n ≡ ±a (5)} (1 - x^n)` (`a = 1`: `1/G(x)`, `a = 2`: `1/H(x)`). -/
noncomputable def RR1 (a n : ℕ) : ℤ[X] := ∏ k ∈ range n, ((1 - X ^ (a + 5 * k)) * (1 - X ^ ((5 - a) + 5 * k)))

lemma stab_RR1 (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 4) : Stab (RR1 a) := by
  unfold RR1
  exact Stab.prod fun k => dvd_mul_sub_one (dvd_factor1 (by omega)) (dvd_factor1 (by omega))

/-- `G(x)` and `H(x)` (Rogers–Ramanujan) in `ℤ⟦X⟧`. -/
noncomputable def Gs : PowerSeries ℤ := PowerSeries.invOfUnit (lim (RR1 1)) 1
noncomputable def Hs : PowerSeries ℤ := PowerSeries.invOfUnit (lim (RR1 2)) 1

lemma lim_P5 (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 4) : lim (P5 a) = lim (RR1 a) * E5s := by
  rw [E5s, ← lim_mul (stab_RR1 a ha ha') stab_E5]
  congr 1; funext n
  simp only [P5, RR1, ← prod_mul_distrib]

/-- **`f(-x,-x⁴)·G(x) = (x⁵;x⁵)_∞`** in `ℤ⟦X⟧`. -/
theorem P5s_mul_G : lim (P5 1) * Gs = E5s := by
  have h : lim (RR1 1) * Gs = 1 := PowerSeries.mul_invOfUnit _ _ (by
    unfold RR1; exact lim_cc fun k => dvd_mul_sub_one (dvd_factor1 (by omega)) (dvd_factor1 (by omega)))
  rw [lim_P5 1 le_rfl (by norm_num)]
  linear_combination (E5s : PowerSeries ℤ) * h

/-- **`f(-x²,-x³)·H(x) = (x⁵;x⁵)_∞`** in `ℤ⟦X⟧`. -/
theorem P5s_mul_H : lim (P5 2) * Hs = E5s := by
  have h : lim (RR1 2) * Hs = 1 := PowerSeries.mul_invOfUnit _ _ (by
    unfold RR1; exact lim_cc fun k => dvd_mul_sub_one (dvd_factor1 (by omega)) (dvd_factor1 (by omega)))
  rw [lim_P5 2 (by norm_num) (by norm_num)]
  linear_combination (E5s : PowerSeries ℤ) * h

lemma stab_J (a0 k : ℕ) (hk : 1 ≤ k) : Stab (J a0 k) := by
  intro n
  have ha : 1 ≤ aOf a0 ∧ aOf a0 ≤ 4 := by unfold aOf; split_ifs <;> omega
  obtain ⟨g, hg⟩ := stab_P5 (aOf a0) ha.1 ha.2 n
  refine ⟨X ^ (k * (a0 * a0)) * X ^ (40 * k * (n + 1) - (n + 1)) * expand ℤ (40 * k) g, ?_⟩
  rw [J, J, ← mul_sub, ← map_sub, hg, map_mul, map_pow, expand_X, ← pow_mul]
  have hle : n + 1 ≤ 40 * k * (n + 1) := by nlinarith
  have : X ^ (40 * k * (n + 1)) = (X ^ (n + 1) * X ^ (40 * k * (n + 1) - (n + 1)) : ℤ[X]) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [this]; ring

/-- `x^{k a0²} f(-x^{40 k a}, -x^{40 k (5-a)})` as a formal power series (limit of `J a0 k K` in `K`). -/
noncomputable def Js (a0 k : ℕ) : PowerSeries ℤ := lim (J a0 k)

/-- **The theta coefficients of `φ_R` are the coefficients of a product of four formal power series**. -/
theorem theta_phiR_series (r : ℕ) (isH : Bool) (N : ℕ) :
    ∃ b0 b1 b2 b3 : ℕ, a0 r isH 0 = b0 ∧ a0 r isH 1 = b1 ∧ a0 r isH 2 = b2 ∧ a0 r isH 3 = b3 ∧
      theta N (phiR r isH) = PowerSeries.coeff N (Js b0 1 * (Js b1 1 * (Js b2 1 * Js b3 5))) := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, ht⟩ := theta_phiR_prod r isH N
  refine ⟨b0, b1, b2, b3, h0, h1, h2, h3, ?_⟩
  have s1 := stab_J b0 1 le_rfl
  have s2 := stab_J b1 1 le_rfl
  have s3 := stab_J b2 1 le_rfl
  have s4 := stab_J b3 5 (by norm_num)
  rw [ht, Js, Js, Js, Js, ← lim_mul s3 s4, ← lim_mul s2 (s3.mul s4), ← lim_mul s1 (s2.mul (s3.mul s4)),
    coeff_lim (s1.mul (s2.mul (s3.mul s4))) (n := N + 1) (by omega)]

lemma expand5_P5_2 (n : ℕ) : expand ℤ 5 (P5 2 n) = P25 10 n := by
  simp only [P5, P25, map_prod, map_mul, map_sub, map_one, map_pow, expand_X, ← pow_mul]
  refine prod_congr rfl fun k _ => ?_
  ring_nf

lemma expand5_P5_1 (n : ℕ) : expand ℤ 5 (P5 1 n) = P25 5 n := by
  simp only [P5, P25, map_prod, map_mul, map_sub, map_one, map_pow, expand_X, ← pow_mul]
  refine prod_congr rfl fun k _ => ?_
  ring_nf

lemma lim_P25_int (a : ℕ) : (P25s a : PowerSeries ℤ) = lim (P25 a) := by
  rw [P25s]; congr 1; funext n; exact Polynomial.map_id

/-- The series `P_H = f(-x,-x⁴)^r f(-x²,-x³)^{3-r} f(-x¹⁰,-x¹⁵)` of the proof (before the scale `x = X^40`). -/
noncomputable def PHs (r : ℕ) : PowerSeries ℤ := lim (P5 1) ^ r * lim (P5 2) ^ (3 - r) * lim (P25 10)
/-- `P_G / x = f(-x,-x⁴)^r f(-x²,-x³)^{3-r} f(-x⁵,-x²⁰)`. -/
noncomputable def PGs (r : ℕ) : PowerSeries ℤ := lim (P5 1) ^ r * lim (P5 2) ^ (3 - r) * lim (P25 5)

/-- **`P_H = E(x⁵)³E(x²⁵) / (G(x)^r H(x)^{3-r} H(x⁵))`** (the definition in the article), in `ℤ⟦X⟧`. -/
theorem PHs_eq (r : ℕ) (hr : r ≤ 3) :
    PHs r * Gs ^ r * Hs ^ (3 - r) * H5s = E5s ^ 3 * lim E25 := by
  have hG := P5s_mul_G
  have hH := P5s_mul_H
  have h10 : lim (P25 10) * (H5s : PowerSeries ℤ) = lim (E25 (R := ℤ)) := by
    have := P25s_eq (R := ℤ) 2 (by norm_num) (by norm_num)
    norm_num at this
    rw [← lim_P25_int, this]
    linear_combination (lim (E25 (R := ℤ))) * (RR5_mul_H5s (R := ℤ))
  have e : PHs r * Gs ^ r * Hs ^ (3 - r) * H5s
      = (lim (P5 1) * Gs) ^ r * (lim (P5 2) * Hs) ^ (3 - r) * (lim (P25 10) * H5s) := by
    rw [PHs]; ring
  rw [e, hG, hH, h10, ← pow_add, Nat.add_sub_cancel' hr]

/-- **`P_G = x E(x⁵)³E(x²⁵) / (G(x)^r H(x)^{3-r} G(x⁵))`**, in `ℤ⟦X⟧` (`PGs` is `P_G / x`). -/
theorem PGs_eq (r : ℕ) (hr : r ≤ 3) :
    PGs r * Gs ^ r * Hs ^ (3 - r) * G5s = E5s ^ 3 * lim E25 := by
  have hG := P5s_mul_G
  have hH := P5s_mul_H
  have h5 : lim (P25 5) * (G5s : PowerSeries ℤ) = lim (E25 (R := ℤ)) := by
    have := P25s_eq (R := ℤ) 1 le_rfl (by norm_num)
    norm_num at this
    rw [← lim_P25_int, this]
    linear_combination (lim (E25 (R := ℤ))) * (RR5_mul_G5s (R := ℤ))
  have e : PGs r * Gs ^ r * Hs ^ (3 - r) * G5s
      = (lim (P5 1) * Gs) ^ r * (lim (P5 2) * Hs) ^ (3 - r) * (lim (P25 5) * G5s) := by
    rw [PGs]; ring
  rw [e, hG, hH, h5, ← pow_add, Nat.add_sub_cancel' hr]
end Pi
