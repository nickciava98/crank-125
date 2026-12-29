import Pi.Psi
import Pi.LemmaN
/-!
The necklace part of Step 2 of the proof of Theorem C125: by Lemma N the sum of `ξ^{Q(m)}` over the canonical
necklaces `m` with `k` parts (`5 ∤ k`) is `ψ_j(k)` (the uniform part contributes `u_k Σ_v ξ^v = 0`), so the sum of
`ζ^{Q(c)} ξ^{Q(m)}` over the tuples (core vector `c`, part size `ν`, number of parts `k`, necklace `m`) with
`|κ(c)| + νk = 5M + 4`, `5 ∤ νk`, is `[x^M] V`. Row 7, round 77 (17/12/2026).
-/
open Finset PowerSeries
open Triple

namespace Pi
open Crank.K125.LemmaN (cnt0 exc wA wB)

/-- The canonical representatives of the necklaces with `k` parts (some `mᵢ = 0`, `Σ i mᵢ ≡ 0`). -/
def Neck (k : ℕ) : Finset (Fin 5 → ℕ) :=
  (Nat.antidiagonalTuple 5 k).filter fun m => (∃ i, m i = 0) ∧ wA m = 0

section
variable {R : Type*} [CommRing R]

lemma card_neck_fiber (k : ℕ) (b : ZMod 5) : #((Neck k).filter fun m => wB m = b) = cnt0 k b := by
  unfold Neck cnt0
  rw [filter_filter]
  congr 1
  ext m; simp [and_assoc]

/-- **Lemma N in sum form**: for `5 ∤ k` and `1 + ξ + … + ξ⁴ = 0`, `Σ_{m necklace, k parts} ξ^{Q(m)} = ψ_j(k)`. -/
theorem neck_sum (ξ : R) (hs : 1 + ξ + ξ ^ 2 + ξ ^ 3 + ξ ^ 4 = 0) (k : ℕ) (hk : k % 5 ≠ 0) :
    ∑ m ∈ Neck k, ξ ^ (wB m).val = psiJ ξ (k % 5) := by
  rw [← sum_fiberwise_of_maps_to (s := Neck k) (t := univ) (g := wB) (fun _ _ => mem_univ _)]
  have hf : ∀ b : ZMod 5, ∑ m ∈ (Neck k).filter (fun m => wB m = b), ξ ^ (wB m).val
      = ((cnt0 k b : ℤ) : R) * ξ ^ b.val := by
    intro b
    rw [sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2], sum_const, card_neck_fiber, nsmul_eq_mul]
    simp
  simp_rw [hf]
  have hN : ∀ b : ZMod 5, ((cnt0 k b : ℤ) : R)
      = (((cnt0 k 0 : ℤ) - exc (k % 5) 0 : ℤ) : R) + ((exc (k % 5) b : ℤ) : R) := by
    intro b
    have := Crank.K125.LemmaN.lemmaN k hk b
    rw [← Int.cast_add]; congr 1; linarith
  simp_rw [hN, add_mul, sum_add_distrib, ← mul_sum]
  have hz : ∀ f : ZMod 5 → R, ∑ v, f v = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => Fin.sum_univ_five f
  have v1 : (1 : ZMod 5).val = 1 := rfl
  have v2 : (2 : ZMod 5).val = 2 := rfl
  have v3 : (3 : ZMod 5).val = 3 := rfl
  have v4 : (4 : ZMod 5).val = 4 := rfl
  rw [hz (fun b => ξ ^ b.val), v1, v2, v3, v4, ZMod.val_zero, pow_zero, pow_one,
    show 1 + ξ + ξ ^ 2 + ξ ^ 3 + ξ ^ 4 = 0 from hs, mul_zero, zero_add]
  rfl

/-- **The necklace part of Step 2**: `[x^M] V` is the sum of `ζ^{Q(c)} ξ^{Q(m)}` over the core vectors `c` with
`|κ(c)| = n`, the divisors `k` of `t = 5M + 4 − n` (`k` parts of size `t/k`), `5 ∤ t`, and the necklaces `m` with `k`
parts. -/
theorem VserJ_coeff (ζ ξ : R) (hξ : 1 + ξ + ξ ^ 2 + ξ ^ 3 + ξ ^ 4 = 0) (M : ℕ) :
    coeff M (VserJ ζ ξ) = ∑ p ∈ antidiagonal (5 * M + 4),
      (if 5 ∣ p.2 then 0 else ∑ c ∈ coreSet (8 * (p.1 : ℤ) + 8) (p.1 : ℤ), ∑ k ∈ p.2.divisors,
        ∑ m ∈ Neck k, pw ζ (quad c) * ξ ^ (wB m).val) := by
  rw [VserJ, coeff_mk, coeff_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [Aser, BserJ, coeff_mk, coeff_mk]
  split_ifs with h
  · rw [mul_zero]
  · rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk5 : k % 5 ≠ 0 := by
      intro h0
      exact h (dvd_trans (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_of_mem_divisors hk))
    rw [← neck_sum ξ hξ k hk5, mul_sum]

/-- **Step 2 at the level of the model**, with the factor `1/E` of `π`: for `K ≡ 2, 3, 4 (mod 5)`,
`Σ_{M + p = K} [x^p](1/E) · Σ_{(c, k, m)} ζ^{Q(c)} ξ^{Q(m)} = 0` (the inner sum as in `VserJ_coeff`). -/
theorem step2_model (ζ ξ : R) (h5 : ζ ^ 5 = 1) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0)
    (hξ : 1 + ξ + ξ ^ 2 + ξ ^ 3 + ξ ^ 4 = 0) (K : ℕ) (hK : K % 5 = 2 ∨ K % 5 = 3 ∨ K % 5 = 4) :
    ∑ q ∈ antidiagonal K, (∑ p ∈ antidiagonal (5 * q.1 + 4),
      (if 5 ∣ p.2 then 0 else ∑ c ∈ coreSet (8 * (p.1 : ℤ) + 8) (p.1 : ℤ), ∑ k ∈ p.2.divisors,
        ∑ m ∈ Neck k, pw ζ (quad c) * ξ ^ (wB m).val)) * coeff q.2 (invE : PowerSeries R) = 0 := by
  refine Eq.trans ?_ (VserJ_vanish ζ ξ h5 hs hξ K hK)
  rw [coeff_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [VserJ_coeff ζ ξ hξ]

end

end Pi
