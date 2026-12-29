import Pi.Step1
import Pi.LemmaA
/-!
The theorem on the twisted cores (`conj:Adiss`) for `r = 0, 1, 2, 3`, in the variables of the n-vectors: for every `N`,
`Σ ζ^{Q(c)}` over the 5-cores with `8(|κ| + 1) = N` and `Σ i cᵢ ≡ r` is `c_{α,r}·[X^N] X^{8(r+1)}·D_r(X⁴⁰)`, with
`D_r = E(x⁵)³ G(x)^{1-r} H(x)^{r-2} F(ζ, x)` and `c_{α,0..3} = 1, ζ⁻¹, 1 + ζ, -(1 + ζ⁻¹)`.
-/
namespace Pi
open Finset Polynomial Triple

/-- The signed counts of a certificate are the theta coefficients of `φ_R`, hence (`cores_series_PHG`) the coefficients of
`X^{8(r+1)} P_H(X⁴⁰)` (`H`) or `X^{8(r+1)+40} (P_G/x)(X⁴⁰)` (`G`). -/
theorem theta_eq_coeff (r : ℕ) (hr : r ≤ 3) (isH : Bool) (rels : List (V × ℤ)) (hc : certOK r isH rels = true)
    (hε : (classes r isH).2.2 ≠ 0) (N : ℕ) :
    theta N (phiR r isH) = PowerSeries.coeff N (if isH then PowerSeries.X ^ (8 * (r + 1)) * dil 40 (PHs r)
      else PowerSeries.X ^ (8 * (r + 1) + 40) * dil 40 (PGs r)) := by
  have h1 := cores_eq_phiR r isH rels hc N
  have h2 := cores_series_PHG r hr isH rels hc N
  exact mul_left_cancel₀ hε (h1.symm.trans h2)

section
variable {R : Type*} [CommRing R]

/-- The dilation `F(X) ↦ F(X^c)` over `R`. -/
noncomputable def dilR (c : ℕ) (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun N => if c ∣ N then PowerSeries.coeff (N / c) F else 0

lemma coeff_shift_dilR_map (s c N : ℕ) (F : PowerSeries ℤ) :
    PowerSeries.coeff N (PowerSeries.X ^ s * dilR c (PowerSeries.map (Int.castRingHom R) F))
      = ((PowerSeries.coeff N (PowerSeries.X ^ s * dil c F) : ℤ) : R) := by
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs
  · simp only [dilR, dil, PowerSeries.coeff_mk, PowerSeries.coeff_map]
    split_ifs <;> simp
  · simp

lemma dilR_add (c : ℕ) (F G : PowerSeries R) : dilR c (F + G) = dilR c F + dilR c G := by
  ext N
  simp only [dilR, PowerSeries.coeff_mk, map_add]
  split_ifs <;> simp

lemma dilR_C_mul (c : ℕ) (a : R) (F : PowerSeries R) :
    dilR c (PowerSeries.C a * F) = PowerSeries.C a * dilR c F := by
  ext N
  simp only [dilR, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  split_ifs <;> simp

lemma dilR_X_mul (c : ℕ) (hc : 0 < c) (F : PowerSeries R) :
    dilR c (PowerSeries.X * F) = PowerSeries.X ^ c * dilR c F := by
  ext N
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [dilR, PowerSeries.coeff_mk]
  by_cases hN : c ≤ N
  · rw [if_pos hN]
    by_cases hd : c ∣ N
    · obtain ⟨k, rfl⟩ := hd
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; omega
        · exact h
      have e1 : c * k - c = c * (k - 1) := by rw [Nat.mul_sub, mul_one]
      rw [if_pos (dvd_mul_right c k), e1, if_pos (dvd_mul_right c (k - 1)), Nat.mul_div_cancel_left k hc,
        Nat.mul_div_cancel_left (k - 1) hc]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [PowerSeries.coeff_succ_X_mul, Nat.add_sub_cancel]
    · rw [if_neg hd, if_neg]
      intro h
      apply hd
      have := Nat.dvd_add h (dvd_refl c)
      rwa [Nat.sub_add_cancel hN] at this
  · rw [if_neg hN]
    split_ifs with hd
    · obtain ⟨k, rfl⟩ := hd
      have hk : k = 0 := by
        rcases Nat.eq_zero_or_pos k with h | h
        · exact h
        · exfalso; apply hN; nlinarith
      subst hk
      simp
    · rfl

/-- The constants `c_{α,r}` (`ζ = ω^α`, `ζ⁻¹ = ζ⁴`). -/
def cA (ζ : R) : ℕ → R
  | 0 => 1
  | 1 => ζ ^ 4
  | 2 => 1 + ζ
  | 3 => -(1 + ζ ^ 4)
  | _ => 0

lemma step1_coeff (ζ : R) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (r : ℕ) (hr : r ≤ 3) (N : ℕ) :
    PowerSeries.coeff N (PowerSeries.X ^ (8 * (r + 1)) * dilR 40 (E5s ^ 3
        * PowerSeries.map (Int.castRingHom R) (GH r) * Fs ζ))
      = ((PowerSeries.coeff N (PowerSeries.X ^ (8 * (r + 1)) * dil 40 (PHs r)) : ℤ) : R)
        + (ζ + ζ ^ 4) * ((PowerSeries.coeff N (PowerSeries.X ^ (8 * (r + 1) + 40) * dil 40 (PGs r)) : ℤ) : R) := by
  rw [← step1 ζ hs r hr, dilR_add, mul_assoc, dilR_C_mul, dilR_X_mul 40 (by norm_num), mul_add, map_add,
    ← coeff_shift_dilR_map, ← coeff_shift_dilR_map, pow_add,
    show PowerSeries.X ^ (8 * (r + 1)) * (PowerSeries.C (ζ + ζ ^ 4) * (PowerSeries.X ^ 40
      * dilR 40 (PowerSeries.map (Int.castRingHom R) (PGs r))))
      = PowerSeries.C (ζ + ζ ^ 4) * (PowerSeries.X ^ (8 * (r + 1)) * PowerSeries.X ^ 40
        * dilR 40 (PowerSeries.map (Int.castRingHom R) (PGs r))) by ring, PowerSeries.coeff_C_mul]

/-- **Theorem `conj:Adiss`, components `r = 0, 1, 2, 3`, in the variables of the n-vectors.** In a commutative ring with
`ζ⁵ = 1` and `1 + ζ + ζ² + ζ³ + ζ⁴ = 0`, for every `N` the sum of `ζ^{Q(c)}` over the 5-cores (n-vectors) with
`8(|κ| + 1) = N` and `Σ i cᵢ ≡ r (mod 5)` is `c_{α,r}·[X^N] X^{8(r+1)}·D_r(X⁴⁰)`, with
`D_r = E(x⁵)³ G(x)^{1-r} H(x)^{r-2} F(ζ, x)` and `F` the Andrews–Garvan crank generating function. -/
theorem adiss (ζ : R) (h5 : ζ ^ 5 = 1) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (r : ℕ) (hr : r ≤ 3) (N : ℕ) :
    ∑ m ∈ coreSet N r, pw ζ (quad m)
      = cA ζ r * PowerSeries.coeff N (PowerSeries.X ^ (8 * (r + 1)) * dilR 40 (E5s ^ 3
          * PowerSeries.map (Int.castRingHom R) (GH r) * Fs ζ)) := by
  rw [step1_coeff ζ hs r hr N]
  interval_cases r
  · have tH := theta_eq_coeff 0 (by norm_num) true rels0H cert0H (by decide) N
    have tG := theta_eq_coeff 0 (by norm_num) false rels0G cert0G (by decide) N
    simp only [Bool.false_eq_true, ↓reduceIte] at tH tG
    simp only [Nat.cast_zero]
    rw [lemmaA0 ζ N hs, tH, tG, cA, one_mul]
  · have tH := theta_eq_coeff 1 (by norm_num) true rels1H cert1H (by decide) N
    have tG := theta_eq_coeff 1 (by norm_num) false rels1G cert1G (by decide) N
    simp only [Bool.false_eq_true, ↓reduceIte] at tH tG
    simp only [Nat.cast_one]
    rw [lemmaA1 ζ N h5 hs, tH, tG, cA]
  · have tH := theta_eq_coeff 2 (by norm_num) true rels2H cert2H (by decide) N
    have tG := theta_eq_coeff 2 (by norm_num) false rels2G cert2G (by decide) N
    simp only [Bool.false_eq_true, ↓reduceIte] at tH tG
    simp only [Nat.cast_ofNat]
    rw [lemmaA2 ζ N h5 hs, tH, tG, cA]
    set a : R := ((PowerSeries.coeff N (PowerSeries.X ^ (8 * (2 + 1)) * dil 40 (PHs 2)) : ℤ) : R)
    set b : R := ((PowerSeries.coeff N (PowerSeries.X ^ (8 * (2 + 1) + 40) * dil 40 (PGs 2)) : ℤ) : R)
    linear_combination (-(a + b)) * hs + (-(ζ ^ 2 * a + b)) * h5
  · have tH := theta_eq_coeff 3 (by norm_num) true rels3H cert3H (by decide) N
    have tG := theta_eq_coeff 3 (by norm_num) false rels3G cert3G (by decide) N
    simp only [Bool.false_eq_true, ↓reduceIte] at tH tG
    simp only [Nat.cast_ofNat]
    rw [lemmaA3 ζ N h5 hs, tH, tG, cA]
    set a : R := ((PowerSeries.coeff N (PowerSeries.X ^ (8 * (3 + 1)) * dil 40 (PHs 3)) : ℤ) : R)
    set b : R := ((PowerSeries.coeff N (PowerSeries.X ^ (8 * (3 + 1) + 40) * dil 40 (PGs 3)) : ℤ) : R)
    linear_combination (a + b) * hs + (ζ * a + (1 + ζ ^ 3) * b) * h5

end
end Pi
