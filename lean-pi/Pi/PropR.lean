import Pi.LemmaK
import Pi.Adiss
/-!
Lemma K in the form of the article (`lem:Bdiss`: `B_j(q) = Σ_s q^s B_s(q⁵)`) and Proposition R (`prop:closed`):
`V = A₀B₄ + A₁B₃ + A₂B₂ + A₃B₁ = K E(x⁵)⁵ F(ζ, x)`, hence `V/E(x) = K E(x⁵)⁵ (G(x⁵) + (ζ + ζ⁻¹) x H(x⁵))` and
`[x^K] V/E = 0` for `K ≡ 2, 3, 4 (mod 5)`. The components `A_r = c_{α,r} E(x⁵)³ G(x)^{1-r} H(x)^{r-2} F(ζ, x)` are the
series of `Pi.adiss` (signed 5-core counts). Row 7, round 77 (17/12/2026).
-/
open Finset
open scoped PowerSeries.WithPiTopology

namespace Pi
open Triple

local notation "ex5" => PowerSeries.expand 5 (by norm_num : (5 : ℕ) ≠ 0)

section expand
variable {R : Type*} [CommRing R]

lemma expand_lim {f : ℕ → Polynomial R} (hf : Stab f) (c : ℕ) (hc : c ≠ 0) :
    PowerSeries.expand c hc (lim f) = lim fun n => Polynomial.expand R c (f n) := by
  ext N
  rw [PowerSeries.coeff_expand]
  simp only [lim, PowerSeries.coeff_mk, Polynomial.coeff_expand (Nat.pos_of_ne_zero hc)]
  split_ifs with h
  · exact (hf.coeff_eq le_rfl (Nat.div_le_self N c)).symm
  · rfl

lemma inv_unique {a b b' : PowerSeries R} (h : a * b = 1) (h' : a * b' = 1) : b = b' := by
  calc b = b * (a * b') := by rw [h', mul_one]
    _ = (a * b) * b' := by ring
    _ = b' := by rw [h, one_mul]

end expand

lemma expand_RR1 (a : ℕ) (ha : a ≤ 5) (n : ℕ) : Polynomial.expand ℤ 5 (RR1 a n) = RR5 a n := by
  unfold RR1 RR5
  rw [map_prod]
  refine prod_congr rfl fun k _ => ?_
  simp only [map_mul, map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
  congr 3 <;> omega

lemma ex_RR1 (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 4) : ex5 (lim (RR1 a)) = lim (RR5 (R := ℤ) a) := by
  rw [expand_lim (stab_RR1 a ha ha')]; congr 1; funext n; exact expand_RR1 a (by omega) n

lemma ex_E5s : ex5 (E5s : PowerSeries ℤ) = lim (E25 (R := ℤ)) := by
  rw [E5s, expand_lim stab_E5]; congr 1; funext n
  unfold E25
  rw [map_prod]
  refine prod_congr rfl fun k _ => ?_
  simp only [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
  congr 2; ring

lemma ex_Gs : ex5 Gs = (G5s : PowerSeries ℤ) := by
  refine inv_unique (a := lim (RR5 (R := ℤ) 1)) ?_ RR5_mul_G5s
  rw [← ex_RR1 1 le_rfl (by norm_num), ← map_mul, RR1_mul_Gs, map_one]

lemma ex_Hs : ex5 Hs = (H5s : PowerSeries ℤ) := by
  refine inv_unique (a := lim (RR5 (R := ℤ) 2)) ?_ RR5_mul_H5s
  rw [← ex_RR1 2 (by norm_num) (by norm_num), ← map_mul, RR1_mul_Hs, map_one]

/-- `T₁ = q B₁(q⁵) + q² B₂(q⁵) + q³ B₃(q⁵)`: the `ψ₁`-parts of the components of `lem:Bdiss`. -/
lemma T1_dissect : (Kron.Tk 1 1 + Kron.Tk 1 2 + Kron.Tk 1 3 + Kron.Tk 1 4)
    = PowerSeries.X * ex5 (E5s ^ 2 * Gs ^ 2 * lim (RR1 2)) + PowerSeries.X ^ 2 * ex5 (E5s ^ 2 * Gs)
      + PowerSeries.X ^ 3 * ex5 (E5s ^ 2 * Hs) := by
  simp only [map_mul, map_pow, ex_E5s, ex_Gs, ex_Hs, ex_RR1 2 (by norm_num) (by norm_num)]
  have hK := Kron.lemmaK_T1
  have hH : lim (RR5 (R := ℤ) 2) * H5s = 1 := RR5_mul_H5s
  set T := Kron.Tk 1 1 + Kron.Tk 1 2 + Kron.Tk 1 3 + Kron.Tk 1 4
  have hT : T = (T * H5s) * lim (RR5 (R := ℤ) 2) := by
    rw [mul_assoc, mul_comm H5s, hH, mul_one]
  rw [hT, hK]
  linear_combination (lim (E25 (R := ℤ)) ^ 2 * (PowerSeries.X ^ 2 * G5s + PowerSeries.X ^ 3 * H5s)) * hH

/-- `T₂ = q² B₂(q⁵) + q³ B₃(q⁵) + q⁴ B₄(q⁵)`: the `ψ₂`-parts of the components of `lem:Bdiss`. -/
lemma T2_dissect : (Kron.Tk 2 1 + Kron.Tk 2 2 + Kron.Tk 2 3 + Kron.Tk 2 4)
    = PowerSeries.X ^ 2 * ex5 (E5s ^ 2 * Gs) - PowerSeries.X ^ 3 * ex5 (E5s ^ 2 * Hs)
      + PowerSeries.X ^ 4 * ex5 (E5s ^ 2 * Hs ^ 2 * lim (RR1 1)) := by
  simp only [map_mul, map_pow, ex_E5s, ex_Gs, ex_Hs, ex_RR1 1 le_rfl (by norm_num)]
  have hK := Kron.lemmaK_T2
  have hG : lim (RR5 (R := ℤ) 1) * G5s = 1 := RR5_mul_G5s
  set T := Kron.Tk 2 1 + Kron.Tk 2 2 + Kron.Tk 2 3 + Kron.Tk 2 4
  have hT : T = (T * G5s) * lim (RR5 (R := ℤ) 1) := by
    rw [mul_assoc, mul_comm G5s, hG, mul_one]
  rw [hT, hK]
  linear_combination (lim (E25 (R := ℤ)) ^ 2 * (PowerSeries.X ^ 2 * G5s - PowerSeries.X ^ 3 * H5s)) * hG

section propR
variable {R : Type*} [CommRing R]

local notation "φ" => PowerSeries.map (Int.castRingHom R)

/-- The integer series of the components `B_s` of `lem:Bdiss` in `x = q⁵`, without the factors `ψ`:
`B_s = Σ_a ψ(a) · bK a s` (`a = 1, 2`). -/
noncomputable def bK : ℕ → ℕ → PowerSeries ℤ
  | 1, 1 => E5s ^ 2 * Gs ^ 2 * lim (RR1 2)
  | 1, 2 => E5s ^ 2 * Gs
  | 1, 3 => E5s ^ 2 * Hs
  | 2, 2 => E5s ^ 2 * Gs
  | 2, 3 => -(E5s ^ 2 * Hs)
  | 2, 4 => E5s ^ 2 * Hs ^ 2 * lim (RR1 1)
  | _, _ => 0

/-- `B_s(x) = ψ₁ bK 1 s + ψ₂ bK 2 s`. -/
noncomputable def Bc (ψ₁ ψ₂ : R) (s : ℕ) : PowerSeries R :=
  PowerSeries.C ψ₁ * φ (bK 1 s) + PowerSeries.C ψ₂ * φ (bK 2 s)

/-- **Lemma K (`lem:Bdiss`) in the form of the article**: for `a = 1, 2`,
`Σ_{b=1}^4 (S(a,b) − S(5−a,5−b)) = Σ_{s=1}^4 q^s · bK a s (q⁵)`; so `B_j(q) = Σ_s q^s B_s(q⁵)` with
`B_s = ψ₁ bK 1 s + ψ₂ bK 2 s`, which are `E(x⁵)²` times `ψ₁G²/H`, `(ψ₁+ψ₂)G`, `(ψ₁−ψ₂)H`, `ψ₂H²/G`. -/
theorem lemmaK_dissect (a : ℕ) (ha : a = 1 ∨ a = 2) :
    (Kron.Tk a 1 + Kron.Tk a 2 + Kron.Tk a 3 + Kron.Tk a 4)
      = ∑ s ∈ Finset.Icc 1 4, PowerSeries.X ^ s * ex5 (bK a s) := by
  rcases ha with rfl | rfl
  · rw [T1_dissect]; simp [Finset.sum_Icc_succ_top, bK]
  · rw [T2_dissect]; simp [Finset.sum_Icc_succ_top, bK]; ring

/-- **Proposition R (`prop:closed`), first formula**: with `A_r = c_{α,r} E(x⁵)³ G^{1−r} H^{r−2} F(ζ, x)` (the series of
`Pi.adiss`) and `B_s` of `lem:Bdiss`, `A₀B₄ + A₁B₃ + A₂B₂ + A₃B₁ = K E(x⁵)⁵ F(ζ, x)` with
`K = ψ₂c₀ + (ψ₁−ψ₂)c₁ + (ψ₁+ψ₂)c₂ + ψ₁c₃`. Pure algebra: `G^{1−r}H^{r−2}` cancels against `B_{4−r}`. -/
theorem propR (ζ ψ₁ ψ₂ : R) :
    ∑ r ∈ Finset.range 4, PowerSeries.C (cA ζ r) * (E5s ^ 3 * φ (GH r) * Fs ζ) * Bc ψ₁ ψ₂ (4 - r)
      = PowerSeries.C (ψ₂ * cA ζ 0 + (ψ₁ - ψ₂) * cA ζ 1 + (ψ₁ + ψ₂) * cA ζ 2 + ψ₁ * cA ζ 3)
          * (E5s : PowerSeries R) ^ 5 * Fs ζ := by
  have hgG : φ (lim (RR1 1)) * φ Gs = 1 := by rw [← map_mul, RR1_mul_Gs, map_one]
  have hhH : φ (lim (RR1 2)) * φ Hs = 1 := by rw [← map_mul, RR1_mul_Hs, map_one]
  have hE : φ (E5s : PowerSeries ℤ) = E5s := map_E5s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Bc, bK, GH, map_mul, map_pow, map_neg, map_zero,
    hE, mul_zero, add_zero, zero_add, map_add, map_sub]
  set g := φ (lim (RR1 1)); set h := φ (lim (RR1 2)); set G := φ Gs; set H := φ Hs
  set e : PowerSeries R := E5s; set F := Fs ζ
  linear_combination (PowerSeries.C (cA ζ 0) * PowerSeries.C ψ₂ * e ^ 5 * F * (G * g * (h * H + 1)))
      * hhH
    + (PowerSeries.C (cA ζ 0) * PowerSeries.C ψ₂ * e ^ 5 * F) * hgG
    + ((PowerSeries.C (cA ζ 1) * (PowerSeries.C ψ₁ - PowerSeries.C ψ₂)) * e ^ 5 * F) * hhH
    + ((PowerSeries.C (cA ζ 2) * (PowerSeries.C ψ₁ + PowerSeries.C ψ₂)) * e ^ 5 * F) * hgG
    + (PowerSeries.C (cA ζ 3) * PowerSeries.C ψ₁ * e ^ 5 * F * (g * G + 1)) * hgG
    + (PowerSeries.C (cA ζ 3) * PowerSeries.C ψ₁ * e ^ 5 * F * (g * G) ^ 2) * hhH

lemma ex_E1s : ex5 E1s = (E5s : PowerSeries ℤ) := by
  rw [E1s, expand_lim stab_E1, E5s]; congr 1; funext n
  rw [map_prod]
  refine prod_congr rfl fun k _ => ?_
  simp only [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]

lemma map_RR5 (a : ℕ) : φ (lim (RR5 (R := ℤ) a)) = lim (RR5 (R := R) a) := by
  rw [map_lim]; congr 1; funext n; simp [RR5, Polynomial.map_prod]

lemma map_G5s : φ (G5s : PowerSeries ℤ) = G5s :=
  inv_unique (a := lim (RR5 (R := R) 1)) (by rw [← map_RR5, ← map_mul, RR5_mul_G5s, map_one]) RR5_mul_G5s

lemma map_H5s : φ (H5s : PowerSeries ℤ) = H5s :=
  inv_unique (a := lim (RR5 (R := R) 2)) (by rw [← map_RR5, ← map_mul, RR5_mul_H5s, map_one]) RR5_mul_H5s

/-- **Proposition R, second formula**: `F(ζ, x) = E(x) (G(x⁵) + (ζ + ζ⁻¹) x H(x⁵))`, so
`V = K E(x⁵)⁵ F(ζ, x) = E(x) · K E(x⁵)⁵ (G(x⁵) + (ζ + ζ⁻¹) x H(x⁵))`. -/
theorem propR_closed (ζ K : R) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    PowerSeries.C K * (E5s : PowerSeries R) ^ 5 * Fs ζ
      = φ E1s * (PowerSeries.C K * E5s ^ 5 * (G5s + PowerSeries.C (ζ + ζ ^ 4) * PowerSeries.X * H5s)) := by
  rw [Fs, inv_D2s_eq ζ hs]; ring

/-- **Proposition R, the vanishing**: the coefficients of `V/E = K E(x⁵)⁵ (G(x⁵) + (ζ + ζ⁻¹) x H(x⁵))` at
`x^n`, `n ≡ 2, 3, 4 (mod 5)`, are `0` (no modular step). -/
theorem propR_vanish (ζ K : R) (n : ℕ) (hn : n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) :
    PowerSeries.coeff n (PowerSeries.C K * (E5s : PowerSeries R) ^ 5
      * (G5s + PowerSeries.C (ζ + ζ ^ 4) * PowerSeries.X * H5s)) = 0 := by
  have hG : (E5s : PowerSeries R) ^ 5 * G5s = φ (ex5 (E1s ^ 5 * Gs)) := by
    rw [map_mul, map_pow, ex_E1s, ex_Gs, map_mul, map_pow, map_E5s, map_G5s]
  have hH : (E5s : PowerSeries R) ^ 5 * H5s = φ (ex5 (E1s ^ 5 * Hs)) := by
    rw [map_mul, map_pow, ex_E1s, ex_Hs, map_mul, map_pow, map_E5s, map_H5s]
  have e : PowerSeries.C K * (E5s : PowerSeries R) ^ 5
      * (G5s + PowerSeries.C (ζ + ζ ^ 4) * PowerSeries.X * H5s)
      = PowerSeries.C K * ((E5s : PowerSeries R) ^ 5 * G5s)
        + PowerSeries.C (K * (ζ + ζ ^ 4)) * (PowerSeries.X * ((E5s : PowerSeries R) ^ 5 * H5s)) := by
    rw [map_mul]; ring
  have h5 : ¬ 5 ∣ n := by omega
  rw [e, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hG, hH, PowerSeries.coeff_map,
    PowerSeries.coeff_expand, if_neg h5]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map, PowerSeries.coeff_expand,
    if_neg (by omega)]
  simp

end propR

end Pi
