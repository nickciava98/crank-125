import Pi.Neck
/-! # `1/E(x) = Σ p(n) xⁿ`: the coefficients of `invE` count the partitions

`E1s = ∏_{k≥1}(1 − x^k)` is the limit of the truncated products (`Pi/Step1.lean`) and `invE` its inverse in `R⟦x⟧`
(`Pi/Vdef.lean`). With Mathlib's `Nat.Partition.genFun` (product formula `hasProd_genFun`) we prove
`coeff n invE = #(partitions of n)` in every commutative ring (`coeff_invE`): the count of the partition `π` in
Step 2 of Theorem C125 by the coefficients of `1/E`. Mathlib lists this case of `genFun` as a TODO. -/
open Finset PowerSeries Nat.Partition
open scoped PowerSeries.WithPiTopology

namespace Pi
open Crank.K125.LemmaN (wB)

lemma factor_eq (i : ℕ) :
    (1 : PowerSeries ℤ) + ∑' j, (1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)) =
      ∑' j, ((X : PowerSeries ℤ) ^ (i + 1)) ^ j := by
  have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero (f := (X : PowerSeries ℤ) ^ (i + 1)) (by simp)
  rw [hs.tsum_eq_zero_add]
  simp [pow_mul]

lemma factor_mul (i : ℕ) : (∑' j, ((X : PowerSeries ℤ) ^ (i + 1)) ^ j) * (1 - X ^ (i + 1)) = 1 :=
  WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

lemma dvd_prod_sub_one (n : ℕ) (t : Finset ℕ) (ht : ∀ i ∈ t, n ≤ i) :
    (X : PowerSeries ℤ) ^ (n + 1) ∣ ∏ i ∈ t, (1 - (X : PowerSeries ℤ) ^ (i + 1)) - 1 := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha]
    have h1 := ih (fun i hi => ht i (mem_insert_of_mem hi))
    have h2 : (X : PowerSeries ℤ) ^ (n + 1) ∣ X ^ (a + 1) :=
      pow_dvd_pow _ (by have := ht a (mem_insert_self a t); omega)
    have e : (1 - (X : PowerSeries ℤ) ^ (a + 1)) * ∏ i ∈ t, (1 - X ^ (i + 1)) - 1 =
        (∏ i ∈ t, (1 - X ^ (i + 1)) - 1) - X ^ (a + 1) * ∏ i ∈ t, (1 - X ^ (i + 1)) := by ring
    rw [e]
    exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)

lemma coe_prod_E (n : ℕ) :
    ((∏ k ∈ range n, (1 - Polynomial.X ^ (k + 1) : Polynomial ℤ) : Polynomial ℤ) : PowerSeries ℤ) =
      ∏ k ∈ range n, (1 - (X : PowerSeries ℤ) ^ (k + 1)) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  simp

lemma hasProd_E1s : HasProd (fun i => (1 : PowerSeries ℤ) - X ^ (i + 1)) E1s := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_atTop_of_eventually_const (fun s (hs : s ≥ range (d + 1)) => ?_)
  rw [← prod_sdiff hs]
  have hdvd := dvd_prod_sub_one d (s \ range (d + 1)) (fun i hi => by
    rw [mem_sdiff, mem_range] at hi; omega)
  set B := ∏ i ∈ s \ range (d + 1), (1 - (X : PowerSeries ℤ) ^ (i + 1))
  set A := ∏ i ∈ range (d + 1), (1 - (X : PowerSeries ℤ) ^ (i + 1))
  have e : B * A = A + (B - 1) * A := by ring
  rw [e, map_add, X_pow_dvd_iff.1 (dvd_mul_of_dvd_left hdvd A) d (lt_add_one d), add_zero, E1s,
    Triple.coeff_lim stab_E1 (Nat.le_succ d), ← Polynomial.coeff_coe, Nat.succ_eq_add_one, coe_prod_E]

theorem genFun_mul_E1s : genFun (fun _ _ => (1 : ℤ)) * E1s = 1 := by
  have h := (hasProd_genFun (fun _ _ => (1 : ℤ))).mul hasProd_E1s
  have hf : ∀ b : ℕ, ((1 : PowerSeries ℤ) + ∑' (j : ℕ), (1 : ℤ) • (X : PowerSeries ℤ) ^ ((b + 1) * (j + 1))) *
      (1 - X ^ (b + 1)) = 1 := fun b => by
    rw [factor_eq, factor_mul]
  have h2 : HasProd (fun _ : ℕ => (1 : PowerSeries ℤ)) (genFun (fun _ _ => (1 : ℤ)) * E1s) := by
    convert h using 2 with b
    exact (hf b).symm
  exact h2.unique hasProd_one

lemma coeff_genFun_one (n : ℕ) : coeff n (genFun (fun _ _ => (1 : ℤ))) = (Fintype.card n.Partition : ℤ) := by
  rw [coeff_genFun]
  simp [Finsupp.prod]

section
variable {R : Type*} [CommRing R]

local notation "φ" => PowerSeries.map (Int.castRingHom R)

theorem invE_eq_genFun : (invE : PowerSeries R) = φ (genFun (fun _ _ => (1 : ℤ))) := by
  have h1 : φ (genFun (fun _ _ => (1 : ℤ))) * φ E1s = 1 := by rw [← map_mul, genFun_mul_E1s, map_one]
  have h2 : φ E1s * (invE : PowerSeries R) = 1 := mul_invOfUnit _ _ constantCoeff_E1s
  calc (invE : PowerSeries R) = (φ (genFun (fun _ _ => (1 : ℤ))) * φ E1s) * invE := by rw [h1, one_mul]
    _ = φ (genFun (fun _ _ => (1 : ℤ))) := by rw [mul_assoc, h2, mul_one]

/-- **`1/E = Σ p(n) xⁿ`**: the `n`-th coefficient of `invE` is the number of partitions of `n`. -/
theorem coeff_invE (n : ℕ) : coeff n (invE : PowerSeries R) = (Fintype.card n.Partition : R) := by
  rw [invE_eq_genFun, coeff_map, coeff_genFun_one]
  simp

/-- **Step 2 with the partition `π` counted**: the model sum of `step2_model`, convolved with the number of partitions
of the remaining size, vanishes for `K ≡ 2, 3, 4 (mod 5)`. -/
theorem step2_count (ζ ξ : R) (h5 : ζ ^ 5 = 1) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0)
    (hξ : 1 + ξ + ξ ^ 2 + ξ ^ 3 + ξ ^ 4 = 0) (K : ℕ) (hK : K % 5 = 2 ∨ K % 5 = 3 ∨ K % 5 = 4) :
    ∑ q ∈ antidiagonal K, (∑ p ∈ antidiagonal (5 * q.1 + 4),
      (if 5 ∣ p.2 then 0 else ∑ c ∈ coreSet (8 * (p.1 : ℤ) + 8) (p.1 : ℤ), ∑ k ∈ p.2.divisors,
        ∑ m ∈ Neck k, pw ζ (quad c) * ξ ^ (wB m).val)) * (Fintype.card q.2.Partition : R) = 0 := by
  have h := step2_model ζ ξ h5 hs hξ K hK
  simp only [coeff_invE] at h
  exact h

end

end Pi
