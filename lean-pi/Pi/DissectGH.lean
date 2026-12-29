import Pi.DissectSeries
/-!
The Rogers–Ramanujan form `1/((ζx;x)_∞(ζ⁻¹x;x)_∞) = G(x⁵) + (ζ + ζ⁻¹) x H(x⁵)` in `R⟦X⟧`.
-/
namespace Triple
open Finset Polynomial

section gh
variable {R : Type*} [CommRing R]

/-- Truncation of `∏_{n ≡ ±a (5)} (1 - x^{5n})` (`a = 1`: `1/G(x⁵)`, `a = 2`: `1/H(x⁵)`). -/
noncomputable def RR5 (a n : ℕ) : R[X] := ∏ k ∈ range n, ((1 - X ^ (5 * a + 25 * k)) * (1 - X ^ ((25 - 5 * a) + 25 * k)))
/-- Truncation of `(x²⁵;x²⁵)_∞`. -/
noncomputable def E25 (n : ℕ) : R[X] := ∏ k ∈ range n, (1 - X ^ (25 * (k + 1)))

lemma stab_RR5 (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 4) : Stab (RR5 (R := R) a) := by
  unfold RR5
  exact Stab.prod fun k => dvd_mul_sub_one (dvd_factor1 (by omega)) (dvd_factor1 (by omega))

lemma stab_E25 : Stab (E25 (R := R)) := by
  unfold E25; exact Stab.prod fun k => dvd_factor1 (by omega)

/-- `G(x⁵)` and `H(x⁵)` as formal power series. -/
noncomputable def G5s : PowerSeries R := PowerSeries.invOfUnit (lim (RR5 1)) 1
noncomputable def H5s : PowerSeries R := PowerSeries.invOfUnit (lim (RR5 2)) 1

lemma lim_cc {u : ℕ → R[X]} (hu : ∀ k, X ^ (k + 1) ∣ u k - 1) :
    PowerSeries.constantCoeff (lim fun n => ∏ k ∈ range n, u k) = ((1 : Rˣ) : R) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_lim (Stab.prod hu) (le_refl 0)]
  simp

lemma RR5_mul_G5s : lim (RR5 1) * (G5s : PowerSeries R) = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by
    unfold RR5; exact lim_cc fun k => dvd_mul_sub_one (dvd_factor1 (by omega)) (dvd_factor1 (by omega)))

lemma RR5_mul_H5s : lim (RR5 2) * (H5s : PowerSeries R) = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by
    unfold RR5; exact lim_cc fun k => dvd_mul_sub_one (dvd_factor1 (by omega)) (dvd_factor1 (by omega)))

lemma P25s_eq (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 4) :
    (P25s (5 * a) : PowerSeries R) = lim (RR5 a) * lim E25 := by
  rw [P25s, ← lim_mul (stab_RR5 a ha ha') stab_E25]
  congr 1; funext n
  simp only [P25, RR5, E25, Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, ← prod_mul_distrib]

lemma lim_sub {f : ℕ → R[X]} (hf : Stab f) (c : ℕ) (hc : 1 ≤ c) : lim (fun n => f (c * n)) = lim f := by
  ext N
  rw [lim, PowerSeries.coeff_mk, coeff_lim hf le_rfl, hf.coeff_eq le_rfl (by nlinarith)]

lemma E5_regroup (n : ℕ) : (∏ k ∈ range (5 * n), (1 - X ^ (5 * (k + 1)) : R[X])) = RR5 1 n * RR5 2 n * E25 n := by
  induction n with
  | zero => simp [RR5, E25]
  | succ n ih =>
    rw [show 5 * (n + 1) = 5 * n + 1 + 1 + 1 + 1 + 1 by ring]
    simp only [prod_range_succ, RR5, E25] at ih ⊢
    rw [ih]
    ring

lemma E5s_eq : (E5s : PowerSeries R) = lim (RR5 1) * lim (RR5 2) * lim E25 := by
  rw [E5s, ← lim_sub stab_E5 5 (by norm_num), ← lim_mul (stab_RR5 1 le_rfl (by norm_num)) (stab_RR5 2 (by norm_num) (by norm_num)),
    ← lim_mul ((stab_RR5 1 le_rfl (by norm_num)).mul (stab_RR5 2 (by norm_num) (by norm_num))) stab_E25]
  congr 1; funext n
  exact E5_regroup n

/-- **`1/((ζx;x)_∞(ζ⁻¹x;x)_∞) = G(x⁵) + (ζ + ζ⁻¹)·x·H(x⁵)`** in `R⟦X⟧`, for every commutative ring with
`1 + ζ + ζ² + ζ³ + ζ⁴ = 0` (`ζ⁻¹ = ζ⁴`). -/
theorem inv_D2s_eq (ζ : R) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    PowerSeries.invOfUnit (D2s ζ) 1 = G5s + PowerSeries.C (ζ + ζ ^ 4) * PowerSeries.X * H5s := by
  set g' : PowerSeries R := lim (RR5 1)
  set h' : PowerSeries R := lim (RR5 2)
  set e : PowerSeries R := lim E25
  set c : PowerSeries R := PowerSeries.C (ζ + ζ ^ 4) * PowerSeries.X
  have hG : g' * G5s = 1 := RR5_mul_G5s
  have hH : h' * H5s = 1 := RR5_mul_H5s
  have h10 := P25s_eq (R := R) 2 (by norm_num) (by norm_num)
  have h5 := P25s_eq (R := R) 1 le_rfl (by norm_num)
  norm_num at h10 h5
  have hQ : Q3s ζ = h' * e + c * (g' * e) := by rw [dissect_series ζ hs, h10, h5]
  have hE : (E5s : PowerSeries R) = g' * h' * e := E5s_eq
  have hQD := Q3s_mul_D2s ζ hs
  have h0 : Q3s ζ * (D2s ζ * (G5s + c * H5s) - 1) = 0 := by
    linear_combination (G5s + c * H5s) * hQD + (G5s + c * H5s) * hE - hQ + h' * e * hG + c * g' * e * hH
  have hQi : Q3s ζ * PowerSeries.invOfUnit (Q3s ζ) 1 = 1 := PowerSeries.mul_invOfUnit _ _ (by
    rw [Q3s, show (Q3 ζ : ℕ → R[X]) = fun n => ∏ k ∈ range n, ((1 - Polynomial.C (ζ ^ 2) * X ^ (k + 1))
      * (1 - Polynomial.C (ζ ^ 3) * X ^ (k + 1)) * (1 - X ^ (k + 1))) from rfl]
    exact lim_cc fun k => dvd_mul_sub_one (dvd_mul_sub_one (dvd_factor _ le_rfl) (dvd_factor _ le_rfl))
      (dvd_factor1 le_rfl))
  have key : D2s ζ * (G5s + c * H5s) = 1 := by
    linear_combination PowerSeries.invOfUnit (Q3s ζ) 1 * h0 - (D2s ζ * (G5s + c * H5s) - 1) * hQi
  have hD : D2s ζ * PowerSeries.invOfUnit (D2s ζ) 1 = 1 := PowerSeries.mul_invOfUnit _ _ (constantCoeff_D2s ζ)
  linear_combination (-PowerSeries.invOfUnit (D2s ζ) 1) * key + (G5s + c * H5s) * hD

end gh
end Triple
