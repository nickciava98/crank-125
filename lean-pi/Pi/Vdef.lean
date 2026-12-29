import Pi.Bj
import Pi.Zero
/-!
`A_α(q) = Σ_c ζ^{Q(c)} q^{|κ(c)|}` over the n-vectors `c` of the 5-cores, `V(q) = Σ_M [q^{5M+4}](A_α B_j) q^M` as in
Step 2 of the proof of Theorem C125, and Proposition R (`prop:closed`) for this `V`:
`V = K E(x⁵)⁵ F(ζ, x)` and `[x^K] V/E = 0` for `K ≡ 2, 3, 4 (mod 5)`. Row 7, round 77 (17/12/2026).
-/
open Finset PowerSeries
open Triple

namespace Pi

section
variable {R : Type*} [CommRing R]

local notation "φ" => PowerSeries.map (Int.castRingHom R)
local notation "ex5" => PowerSeries.expand 5 (by norm_num : (5 : ℕ) ≠ 0)

/-- The coefficient of `x^n` in `Σ_{r<5} x^r f_r(x⁵)` is the coefficient of `x^{n/5}` in `f_{n mod 5}`. -/
lemma coeff_dissect (f : ℕ → PowerSeries R) (n : ℕ) :
    coeff n (∑ r ∈ range 5, X ^ r * ex5 (f r)) = coeff (n / 5) (f (n % 5)) := by
  rw [map_sum, sum_eq_single (n % 5)]
  · rw [coeff_X_pow_mul', if_pos (Nat.mod_le n 5), coeff_expand,
      if_pos (by rw [Nat.dvd_iff_mod_eq_zero]; omega), show (n - n % 5) / 5 = n / 5 by omega]
  · intro r hr hne
    rw [mem_range] at hr
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_expand, if_neg (by rw [Nat.dvd_iff_mod_eq_zero]; omega)]
    · rfl
  · intro h; exact absurd (mem_range.2 (Nat.mod_lt n (by norm_num))) h

/-- The coefficient of `x^{5M+4}` in `x^e g(x⁵)`, `e ≤ 8`. -/
lemma coeff_shift4 (g : PowerSeries R) (e M : ℕ) (he : e ≤ 8) :
    coeff (5 * M + 4) (X ^ e * ex5 g) = if e = 4 then coeff M g else 0 := by
  rw [coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · subst h2; rw [coeff_expand, if_pos (by rw [Nat.dvd_iff_mod_eq_zero]; omega),
      show (5 * M + 4 - 4) / 5 = M by omega]
  · rw [coeff_expand, if_neg (by rw [Nat.dvd_iff_mod_eq_zero]; omega)]
  · omega
  · rfl

/-- `[x^{5M+4}] (Σ_r x^r a_r(x⁵)) (Σ_s x^s b_s(x⁵)) = [x^M] Σ_{r+s=4} a_r b_s`. -/
lemma coeff_prod4 (a b : ℕ → PowerSeries R) (M : ℕ) :
    coeff (5 * M + 4) ((∑ r ∈ range 5, X ^ r * ex5 (a r)) * (∑ s ∈ range 5, X ^ s * ex5 (b s)))
      = coeff M (∑ r ∈ range 5, a r * b (4 - r)) := by
  rw [sum_mul_sum, map_sum]
  simp_rw [map_sum]
  have e : ∀ r s, X ^ r * ex5 (a r) * (X ^ s * ex5 (b s)) = X ^ (r + s) * ex5 (a r * b s) := by
    intro r s; rw [map_mul, pow_add]; ring
  simp_rw [e]
  rw [sum_congr rfl fun r hr => sum_congr rfl fun s hs => coeff_shift4 _ (r + s) M (by
    rw [mem_range] at hr hs; omega)]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  rw [sum_eq_single (4 - r)]
  · rw [if_pos (by omega)]
  · intro s hs hne; rw [if_neg (by omega)]
  · intro h; exact absurd (mem_range.2 (by omega)) h

/-- `A_α(q) = Σ_c ζ^{Q(c)} q^{|κ(c)|}` over the n-vectors `c` of the 5-cores (`ζ = ω^α`; `8(|κ|+1) = 4·size2 + 8`,
and `lin c ≡ |κ| (mod 5)`). -/
noncomputable def Aser (ζ : R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ m ∈ coreSet (8 * (n : ℤ) + 8) (n : ℤ), pw ζ (quad m)

/-- `V(q) = Σ_M [q^{5M+4}](A_α B_j) q^M` (Step 2 of the proof of Theorem C125). -/
noncomputable def Vser (ζ ψ₁ ψ₂ : R) : PowerSeries R :=
  PowerSeries.mk fun M => coeff (5 * M + 4) (Aser ζ * Bser ψ₁ ψ₂)

lemma coreSet_mod (N : ℤ) (M r : ℕ) : coreSet N ((5 * M + r : ℕ) : ℤ) = coreSet N (r : ℤ) := by
  unfold coreSet
  refine filter_congr fun m _ => ?_
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- The components `A_r = c_{α,r} E(x⁵)³ G^{1−r} H^{r−2} F(ζ, x)` (`c_{α,4} = 0`). -/
noncomputable def Acomp (ζ : R) (r : ℕ) : PowerSeries R :=
  PowerSeries.C (cA ζ r) * (E5s ^ 3 * φ (GH r) * Fs ζ)

lemma coeff_Aser (ζ : R) (h5 : ζ ^ 5 = 1) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (n : ℕ) :
    coeff n (Aser ζ) = coeff (n / 5) (Acomp ζ (n % 5)) := by
  have hn : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
  set M := n / 5
  set r := n % 5
  have hr : r < 5 := Nat.mod_lt n (by norm_num)
  rw [Aser, coeff_mk, Acomp, coeff_C_mul]
  have hN : 8 * (n : ℤ) + 8 = ((40 * M + 8 * (r + 1) : ℕ) : ℤ) := by rw [hn]; push_cast; ring
  rw [hN, show (n : ℤ) = ((5 * M + r : ℕ) : ℤ) by rw [← hn], coreSet_mod]
  rcases Nat.lt_or_ge r 4 with h4 | h4
  · rw [adiss ζ h5 hs r (by omega) (40 * M + 8 * (r + 1))]
    congr 1
    rw [coeff_X_pow_mul', if_pos (by omega), show 40 * M + 8 * (r + 1) - 8 * (r + 1) = 40 * M by omega, dilR,
      coeff_mk, if_pos (dvd_mul_right 40 M), Nat.mul_div_cancel_left _ (by norm_num)]
  · have r4 : r = 4 := by omega
    rw [r4, show ((4 : ℕ) : ℤ) = 4 by norm_num, lemmaA4 ζ _ hs]
    simp [cA]

/-- `A_α(x) = Σ_{r<5} x^r A_r(x⁵)` (Theorem `conj:Adiss` on the n-vectors, with `A₄ = 0`). -/
theorem Aser_dissect (ζ : R) (h5 : ζ ^ 5 = 1) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    Aser ζ = ∑ r ∈ range 5, X ^ r * ex5 (Acomp ζ r) := by
  ext n; rw [coeff_Aser ζ h5 hs, coeff_dissect]

lemma map_ex5 (f : PowerSeries ℤ) : φ (ex5 f) = ex5 (φ f) := by
  ext n; simp only [coeff_map, coeff_expand]; split_ifs <;> simp

/-- `B_j(x) = Σ_{s<5} x^s B_s(x⁵)`, `B₀ = 0` (Lemma K from the definition of `B_j`). -/
theorem Bser_dissect (ψ₁ ψ₂ : R) : Bser ψ₁ ψ₂ = ∑ s ∈ range 5, X ^ s * ex5 (Bc ψ₁ ψ₂ s) := by
  rw [lemmaK_Bser, show range 5 = insert 0 (Icc 1 4) by decide, sum_insert (by decide)]
  simp only [Bc, bK, map_zero, mul_zero, add_zero, mul_zero, zero_add]
  refine sum_congr rfl fun s _ => ?_
  rw [map_add, map_mul, map_mul, map_ex5, map_ex5]
  simp only [expand_C]

/-- **Proposition R for `V` defined from the n-vectors and the divisor sums**: `V = K E(x⁵)⁵ F(ζ, x)` with
`K = ψ₂c₀ + (ψ₁−ψ₂)c₁ + (ψ₁+ψ₂)c₂ + ψ₁c₃`. -/
theorem Vser_eq (ζ ψ₁ ψ₂ : R) (h5 : ζ ^ 5 = 1) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    Vser ζ ψ₁ ψ₂ = PowerSeries.C (ψ₂ * cA ζ 0 + (ψ₁ - ψ₂) * cA ζ 1 + (ψ₁ + ψ₂) * cA ζ 2 + ψ₁ * cA ζ 3)
      * (E5s : PowerSeries R) ^ 5 * Fs ζ := by
  rw [← propR]
  ext M
  rw [Vser, coeff_mk, Aser_dissect ζ h5 hs, Bser_dissect, coeff_prod4]
  congr 1
  rw [sum_range_succ, Acomp, show cA ζ 4 = 0 from rfl, map_zero, zero_mul, zero_mul, add_zero]
  rfl

lemma constantCoeff_E1s : constantCoeff (φ (E1s : PowerSeries ℤ)) = ((1 : Rˣ) : R) := by
  have h : constantCoeff (E1s : PowerSeries ℤ) = ((1 : ℤˣ) : ℤ) := by
    rw [E1s]; exact lim_cc fun k => dvd_factor1 le_rfl
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h]
  simp

/-- `1/E(x)` in `R⟦x⟧`. -/
noncomputable def invE : PowerSeries R := invOfUnit (φ (E1s : PowerSeries ℤ)) 1

/-- **Proposition R, second formula, for `V` from the definitions**:
`V/E = K E(x⁵)⁵ (G(x⁵) + (ζ + ζ⁻¹) x H(x⁵))`. -/
theorem Vser_div (ζ ψ₁ ψ₂ : R) (h5 : ζ ^ 5 = 1) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    Vser ζ ψ₁ ψ₂ * invE = PowerSeries.C (ψ₂ * cA ζ 0 + (ψ₁ - ψ₂) * cA ζ 1 + (ψ₁ + ψ₂) * cA ζ 2 + ψ₁ * cA ζ 3)
      * E5s ^ 5 * (G5s + PowerSeries.C (ζ + ζ ^ 4) * X * H5s) := by
  rw [Vser_eq ζ ψ₁ ψ₂ h5 hs, propR_closed _ _ hs, invE]
  have hE := mul_invOfUnit (φ (E1s : PowerSeries ℤ)) 1 constantCoeff_E1s
  linear_combination (PowerSeries.C (ψ₂ * cA ζ 0 + (ψ₁ - ψ₂) * cA ζ 1 + (ψ₁ + ψ₂) * cA ζ 2 + ψ₁ * cA ζ 3)
      * E5s ^ 5 * (G5s + PowerSeries.C (ζ + ζ ^ 4) * X * H5s)) * hE

/-- **The analytic step of Theorem C125 for `V` from the definitions**: `[x^K] V/E = 0` for `K ≡ 2, 3, 4 (mod 5)`,
for every commutative ring with `ζ⁵ = 1`, `1 + ζ + … + ζ⁴ = 0` and every `ψ₁, ψ₂`. -/
theorem Vser_vanish (ζ ψ₁ ψ₂ : R) (h5 : ζ ^ 5 = 1) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (K : ℕ)
    (hK : K % 5 = 2 ∨ K % 5 = 3 ∨ K % 5 = 4) : coeff K (Vser ζ ψ₁ ψ₂ * invE) = 0 := by
  rw [Vser_div ζ ψ₁ ψ₂ h5 hs]; exact propR_vanish ζ _ K hK

end

end Pi
