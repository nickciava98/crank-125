import Pi.Vdef
import Pi.LemmaN
/-!
The values `ψ_j(r) = Σ_v e_r(v) ω^{jv}` of the article, with `e_r` of Lemma N (`Crank.K125.LemmaN.exc`,
`Pi/LemmaN.lean`): for `ξ = ω^j`, `1 + ξ + … + ξ⁴ = 0`,
`ψ(1) = 1`, `ψ(2) = 1 + ξ² + ξ³`, `ψ(3) = −ψ(2)`, `ψ(4) = −1`, so `ψ_j` is odd and `B_j = Bser 1 (1 + ξ² + ξ³)`.
Row 7, round 77 (17/12/2026).
-/
open Finset PowerSeries
open Triple

namespace Pi

open Crank.K125.LemmaN (exc)

section
variable {R : Type*} [CommRing R]

/-- `ψ_j(r) = Σ_{v ∈ ℤ/5} e_r(v) ξ^v` with `ξ = ω^j`. -/
def psiJ (ξ : R) (r : ℕ) : R := ∑ v : ZMod 5, (exc r v : R) * ξ ^ v.val

lemma psiJ_eq (ξ : R) (hs : 1 + ξ + ξ ^ 2 + ξ ^ 3 + ξ ^ 4 = 0) (r : ℕ) (hr : r < 5) :
    psiJ ξ r = psiR 1 (1 + ξ ^ 2 + ξ ^ 3) r := by
  unfold psiJ
  have h : ∀ f : ZMod 5 → R, ∑ v, f v = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => Fin.sum_univ_five f
  have v1 : (1 : ZMod 5).val = 1 := rfl
  have v2 : (2 : ZMod 5).val = 2 := rfl
  have v3 : (3 : ZMod 5).val = 3 := rfl
  have v4 : (4 : ZMod 5).val = 4 := rfl
  rw [h]
  interval_cases r <;> simp (config := { decide := true }) [exc, psiR, v1, v2, v3, v4]
  linear_combination hs

/-- `B_j(q) = Σ_{5∤t} (Σ_{k∣t} ψ_j(k)) q^t` with the values of the article. -/
noncomputable def BserJ (ξ : R) : PowerSeries R :=
  PowerSeries.mk fun t => if 5 ∣ t then 0 else ∑ k ∈ t.divisors, psiJ ξ (k % 5)

theorem BserJ_eq (ξ : R) (hs : 1 + ξ + ξ ^ 2 + ξ ^ 3 + ξ ^ 4 = 0) : BserJ ξ = Bser 1 (1 + ξ ^ 2 + ξ ^ 3) := by
  ext t
  simp only [BserJ, Bser, coeff_mk]
  split_ifs
  · rfl
  · exact sum_congr rfl fun k _ => psiJ_eq ξ hs (k % 5) (Nat.mod_lt k (by norm_num))

/-- `V(q) = Σ_M [q^{5M+4}](A_α B_j) q^M` with the values `ψ_j` of the article (`ζ = ω^α`, `ξ = ω^j`). -/
noncomputable def VserJ (ζ ξ : R) : PowerSeries R :=
  PowerSeries.mk fun M => coeff (5 * M + 4) (Aser ζ * BserJ ξ)

/-- **The analytic step of Theorem C125 with the values of the article**: for `ζ = ω^α`, `ξ = ω^j` (both with
`1 + ζ + … + ζ⁴ = 0`), `V/E = K_{α,j} E(x⁵)⁵ (G(x⁵) + (ζ + ζ⁻¹) x H(x⁵))` with
`K_{α,j} = ψ₂c₀ + (ψ₁−ψ₂)c₁ + (ψ₁+ψ₂)c₂ + ψ₁c₃`, `ψ₁ = 1`, `ψ₂ = 1 + ξ² + ξ³`, and `[x^K] V/E = 0` for `K ≡ 2, 3, 4`. -/
theorem VserJ_div (ζ ξ : R) (h5 : ζ ^ 5 = 1) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0)
    (hξ : 1 + ξ + ξ ^ 2 + ξ ^ 3 + ξ ^ 4 = 0) :
    VserJ ζ ξ * invE = PowerSeries.C ((1 + ξ ^ 2 + ξ ^ 3) * cA ζ 0 + (1 - (1 + ξ ^ 2 + ξ ^ 3)) * cA ζ 1
        + (1 + (1 + ξ ^ 2 + ξ ^ 3)) * cA ζ 2 + 1 * cA ζ 3)
      * E5s ^ 5 * (G5s + PowerSeries.C (ζ + ζ ^ 4) * X * H5s) := by
  have : VserJ ζ ξ = Vser ζ 1 (1 + ξ ^ 2 + ξ ^ 3) := by
    ext M; simp only [VserJ, Vser, coeff_mk, BserJ_eq ξ hξ]
  rw [this, Vser_div ζ _ _ h5 hs]

theorem VserJ_vanish (ζ ξ : R) (h5 : ζ ^ 5 = 1) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0)
    (hξ : 1 + ξ + ξ ^ 2 + ξ ^ 3 + ξ ^ 4 = 0) (K : ℕ) (hK : K % 5 = 2 ∨ K % 5 = 3 ∨ K % 5 = 4) :
    coeff K (VserJ ζ ξ * invE) = 0 := by
  rw [VserJ_div ζ ξ h5 hs hξ]; exact propR_vanish ζ _ K hK

end

end Pi
