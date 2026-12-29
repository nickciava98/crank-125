import Pi.CoresSeries
/-!
Step 1 of the theorem on the twisted cores (`conj:Adiss`): in `R⟦X⟧`, for `1 + ζ + … + ζ⁴ = 0` and `r ≤ 3`,
`P_H + (ζ + ζ⁻¹) P_G = E(x⁵)³ G(x)^{1-r} H(x)^{r-2} F(ζ, x)`, with `F(ζ, x) = (x;x)_∞ / ((ζx;x)_∞ (ζ⁻¹x;x)_∞)`.
-/
namespace Pi
open Finset Polynomial Triple

/-- `(x;x)_∞` in `ℤ⟦X⟧`. -/
noncomputable def E1s : PowerSeries ℤ := lim fun n => ∏ k ∈ range n, (1 - X ^ (k + 1) : ℤ[X])

lemma stab_E1 : Stab (fun n => ∏ k ∈ range n, (1 - X ^ (k + 1) : ℤ[X])) :=
  Stab.prod fun _ => dvd_factor1 le_rfl

lemma E1_regroup (n : ℕ) :
    (∏ k ∈ range (5 * n), (1 - X ^ (k + 1) : ℤ[X]))
      = RR1 1 n * RR1 2 n * ∏ k ∈ range n, (1 - X ^ (5 * (k + 1)) : ℤ[X]) := by
  induction n with
  | zero => simp [RR1]
  | succ n ih =>
    rw [show 5 * (n + 1) = 5 * n + 1 + 1 + 1 + 1 + 1 by ring]
    simp only [prod_range_succ, RR1] at ih ⊢
    rw [ih]
    ring

/-- **`(x;x)_∞ = (x⁵;x⁵)_∞ / (G(x) H(x))`**: `E(x) = G(x)⁻¹ H(x)⁻¹ E(x⁵)`. -/
theorem E1s_eq : E1s = lim (RR1 1) * lim (RR1 2) * E5s := by
  rw [E1s, ← lim_sub stab_E1 5 (by norm_num), E5s,
    ← lim_mul (stab_RR1 1 le_rfl (by norm_num)) (stab_RR1 2 (by norm_num) (by norm_num)),
    ← lim_mul ((stab_RR1 1 le_rfl (by norm_num)).mul (stab_RR1 2 (by norm_num) (by norm_num))) stab_E5]
  congr 1; funext n
  exact E1_regroup n

lemma RR1_mul_Gs : lim (RR1 1) * Gs = 1 := PowerSeries.mul_invOfUnit _ _ (by
  unfold RR1; exact lim_cc fun k => dvd_mul_sub_one (dvd_factor1 (by omega)) (dvd_factor1 (by omega)))

lemma RR1_mul_Hs : lim (RR1 2) * Hs = 1 := PowerSeries.mul_invOfUnit _ _ (by
  unfold RR1; exact lim_cc fun k => dvd_mul_sub_one (dvd_factor1 (by omega)) (dvd_factor1 (by omega)))

/-- `G(x)^{1-r} H(x)^{r-2}` for `r = 0, 1, 2, 3`, with `G⁻¹ = lim (RR1 1)`, `H⁻¹ = lim (RR1 2)`. -/
noncomputable def GH : ℕ → PowerSeries ℤ
  | 0 => Gs * lim (RR1 2) ^ 2
  | 1 => lim (RR1 2)
  | 2 => lim (RR1 1)
  | _ => lim (RR1 1) ^ 2 * Hs

section
variable {R : Type*} [CommRing R]

lemma map_lim (f : ℕ → ℤ[X]) :
    PowerSeries.map (Int.castRingHom R) (lim f) = lim fun n => (f n).map (Int.castRingHom R) := by
  ext N
  simp [lim, PowerSeries.coeff_map, Polynomial.coeff_map]

lemma map_E5s : PowerSeries.map (Int.castRingHom R) (E5s : PowerSeries ℤ) = E5s := by
  rw [E5s, map_lim, E5s]
  congr 1; funext n
  simp [Polynomial.map_prod]

/-- The Andrews–Garvan crank generating function `F(ζ, x) = (x;x)_∞ / ((ζx;x)_∞ (ζ⁻¹x;x)_∞)` in `R⟦X⟧`. -/
noncomputable def Fs (ζ : R) : PowerSeries R :=
  PowerSeries.map (Int.castRingHom R) E1s * PowerSeries.invOfUnit (D2s ζ) 1

/-- **Step 1 of `conj:Adiss`**: `P_H + (ζ + ζ⁻¹)·x·(P_G/x) = E(x⁵)³ G(x)^{1-r} H(x)^{r-2} F(ζ, x)` in `R⟦X⟧`, for every
commutative ring with `1 + ζ + ζ² + ζ³ + ζ⁴ = 0` and `r ≤ 3`. -/
theorem step1 (ζ : R) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (r : ℕ) (hr : r ≤ 3) :
    PowerSeries.map (Int.castRingHom R) (PHs r)
        + PowerSeries.C (ζ + ζ ^ 4) * PowerSeries.X * PowerSeries.map (Int.castRingHom R) (PGs r)
      = E5s ^ 3 * PowerSeries.map (Int.castRingHom R) (GH r) * Fs ζ := by
  set φ := PowerSeries.map (Int.castRingHom R)
  set g := φ (lim (RR1 1))
  set h := φ (lim (RR1 2))
  set e : PowerSeries R := E5s
  set iD := PowerSeries.invOfUnit (D2s ζ) 1
  have hgG : g * φ Gs = 1 := by rw [← map_mul, RR1_mul_Gs, map_one]
  have hhH : h * φ Hs = 1 := by rw [← map_mul, RR1_mul_Hs, map_one]
  have hP1 : φ (lim (P5 1)) = g * e := by rw [lim_P5 1 le_rfl (by norm_num), map_mul, map_E5s]
  have hP2 : φ (lim (P5 2)) = h * e := by rw [lim_P5 2 (by norm_num) (by norm_num), map_mul, map_E5s]
  have h10 : φ (lim (P25 10)) = P25s 10 := by rw [map_lim]; rfl
  have h5 : φ (lim (P25 5)) = P25s 5 := by rw [map_lim]; rfl
  have hE1 : φ E1s = g * h * e := by rw [E1s_eq, map_mul, map_mul, map_E5s]
  have hQ := dissect_series ζ hs
  have hQd := Q3s_eq_div ζ hs
  have hL : φ (PHs r) + PowerSeries.C (ζ + ζ ^ 4) * PowerSeries.X * φ (PGs r)
      = (g * e) ^ r * (h * e) ^ (3 - r) * (e * iD) := by
    rw [PHs, PGs, map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow, hP1, hP2, h10, h5,
      ← hQd, hQ]
    ring
  rw [hL, Fs, hE1]
  interval_cases r
  · simp only [GH, map_mul, map_pow]
    linear_combination (-(e ^ 4 * h ^ 3 * iD)) * hgG
  · simp only [GH]; ring
  · simp only [GH]; ring
  · simp only [GH, map_mul, map_pow]
    linear_combination (-(e ^ 4 * g ^ 3 * iD)) * hhH

end
end Pi
