import Pi.PartGF
import Pi.Crank5
/-! # Step 2 of Theorem C125 on the model: equidistribution of `L = αQ(c) + jQ(m)`

Item 5(d) of the README list. `step2_count` says that the twisted sum `Σ ζ^{Q(c)} ξ^{Q(m)}` over the model tuples
of `R₁(K)` (core vector `c`, divisor `k` of the part size, canonical necklace `m` with `k` parts, partition `π` of the
remaining size, counted by `p(·)`) vanishes for `K ≡ 2, 3, 4 (mod 5)`. With `ζ = μ^α`, `ξ = μ^j` for a primitive fifth
root `μ` this is the character sum of `L = αQ(c) + jQ(m)`, and the crank criterion (`Pi/Crank5.lean`) turns it into
the statement that the five classes of `L` contain the same number of model tuples (`model_equi`). -/
open Finset

namespace Pi
open Crank.K125.LemmaN (wB)

/-- The model functional: the sum of a weight `g(c, m)` over the tuples `(q, p, c, k, m, π)` of `R₁(K)`, with the
partition `π` of `q.2` counted by `p(q.2)`. -/
noncomputable def modelSum (K : ℕ) (g : C4 → (Fin 5 → ℕ) → ℂ) : ℂ :=
  ∑ q ∈ antidiagonal K, (∑ p ∈ antidiagonal (5 * q.1 + 4),
    (if 5 ∣ p.2 then 0 else ∑ c ∈ coreSet (8 * (p.1 : ℤ) + 8) (p.1 : ℤ), ∑ k ∈ p.2.divisors,
      ∑ m ∈ Neck k, g c m)) * (Fintype.card q.2.Partition : ℂ)

/-- The statistic of Theorem C125 on `R₁`: `L = αQ(c) + jQ(m) (mod 5)`. -/
def statL (α j : ZMod 5) (c : C4) (m : Fin 5 → ℕ) : ZMod 5 := α * (quad c : ZMod 5) + j * wB m

/-- The number of model tuples of `R₁(K)` with `L = v`. -/
def modelCount (K : ℕ) (α j v : ZMod 5) : ℕ :=
  ∑ q ∈ antidiagonal K, (∑ p ∈ antidiagonal (5 * q.1 + 4),
    (if 5 ∣ p.2 then 0 else ∑ c ∈ coreSet (8 * (p.1 : ℤ) + 8) (p.1 : ℤ), ∑ k ∈ p.2.divisors,
      ∑ m ∈ Neck k, if statL α j c m = v then 1 else 0)) * Fintype.card q.2.Partition

lemma modelCount_cast (K : ℕ) (α j v : ZMod 5) :
    (modelCount K α j v : ℂ) = modelSum K (fun c m => if statL α j c m = v then 1 else 0) := by
  simp only [modelCount, modelSum, Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]

lemma modelSum_add (K : ℕ) (g h : C4 → (Fin 5 → ℕ) → ℂ) :
    modelSum K (fun c m => g c m + h c m) = modelSum K g + modelSum K h := by
  unfold modelSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← add_mul, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  split_ifs
  · simp
  · simp only [sum_add_distrib]

lemma modelSum_zero (K : ℕ) : modelSum K (fun _ _ => 0) = 0 := by
  unfold modelSum
  refine sum_eq_zero fun q _ => ?_
  have h : ∀ p ∈ antidiagonal (5 * q.1 + 4), (if 5 ∣ p.2 then (0 : ℂ) else
      ∑ c ∈ coreSet (8 * (p.1 : ℤ) + 8) (p.1 : ℤ), ∑ k ∈ p.2.divisors, ∑ m ∈ Neck k, (0 : ℂ)) = 0 := by
    intro p _; split_ifs <;> simp
  rw [sum_eq_zero h, zero_mul]

lemma modelSum_sum {ι : Type*} (K : ℕ) (s : Finset ι) (g : ι → C4 → (Fin 5 → ℕ) → ℂ) :
    modelSum K (fun c m => ∑ i ∈ s, g i c m) = ∑ i ∈ s, modelSum K (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using modelSum_zero K
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [modelSum_add, ih]

lemma modelSum_mul (K : ℕ) (g : C4 → (Fin 5 → ℕ) → ℂ) (a : ℂ) :
    modelSum K (fun c m => g c m * a) = modelSum K g * a := by
  unfold modelSum
  rw [sum_mul]
  refine sum_congr rfl fun q _ => ?_
  have h : (∑ p ∈ antidiagonal (5 * q.1 + 4), (if 5 ∣ p.2 then (0 : ℂ) else
      ∑ c ∈ coreSet (8 * (p.1 : ℤ) + 8) (p.1 : ℤ), ∑ k ∈ p.2.divisors, ∑ m ∈ Neck k, g c m * a)) =
      (∑ p ∈ antidiagonal (5 * q.1 + 4), (if 5 ∣ p.2 then (0 : ℂ) else
      ∑ c ∈ coreSet (8 * (p.1 : ℤ) + 8) (p.1 : ℤ), ∑ k ∈ p.2.divisors, ∑ m ∈ Neck k, g c m)) * a := by
    rw [sum_mul]
    refine sum_congr rfl fun p _ => ?_
    split_ifs
    · simp
    · simp only [sum_mul]
  rw [h, mul_right_comm]

section roots
variable {μ : ℂ}

lemma pow_mod5 (h5 : μ ^ 5 = 1) (n : ℕ) : μ ^ n = μ ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, h5, one_pow, one_mul]

lemma pow_val_add (h5 : μ ^ 5 = 1) (x y : ZMod 5) : μ ^ (x + y).val = μ ^ x.val * μ ^ y.val := by
  rw [ZMod.val_add, ← pow_mod5 h5, pow_add]

lemma pow_val_mul (h5 : μ ^ 5 = 1) (x y : ZMod 5) : μ ^ (x * y).val = (μ ^ x.val) ^ y.val := by
  rw [ZMod.val_mul, ← pow_mod5 h5, pow_mul]

lemma val_intCast5 (t : ℤ) : (t % 5).toNat = (t : ZMod 5).val := by
  have h := ZMod.val_intCast (n := 5) t
  push_cast at h
  rw [← h, Int.toNat_natCast]

lemma pow_statL (h5 : μ ^ 5 = 1) (α j : ZMod 5) (c : C4) (m : Fin 5 → ℕ) :
    μ ^ (statL α j c m).val = pw (μ ^ α.val) (quad c) * (μ ^ j.val) ^ (wB m).val := by
  rw [statL, pow_val_add h5, pow_val_mul h5, pow_val_mul h5, pw, val_intCast5]

lemma primitive_pow (hμ : IsPrimitiveRoot μ 5) {α : ZMod 5} (hα : α ≠ 0) : IsPrimitiveRoot (μ ^ α.val) 5 := by
  refine hμ.pow_of_coprime _ ?_
  have h0 : α.val ≠ 0 := fun h => hα ((ZMod.val_eq_zero α).1 h)
  have hl : α.val < 5 := ZMod.val_lt α
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).2 ?_)
  omega

end roots

/-- **Step 2 on the model**: for `α, j ≢ 0` and `K ≡ 2, 3, 4 (mod 5)` the character sum of `L` over the model tuples
of `R₁(K)` vanishes. -/
theorem model_charSum (α j : ZMod 5) (hα : α ≠ 0) (hj : j ≠ 0) (K : ℕ) (hK : K % 5 = 2 ∨ K % 5 = 3 ∨ K % 5 = 4) :
    modelSum K (fun c m => Complex.exp (2 * Real.pi * Complex.I / 5) ^ (statL α j c m).val) = 0 := by
  set μ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hμ : IsPrimitiveRoot μ 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have h5 : μ ^ 5 = 1 := hμ.pow_eq_one
  have hζ := primitive_pow hμ hα
  have hξ := primitive_pow hμ hj
  have hz := step2_count (R := ℂ) (μ ^ α.val) (μ ^ j.val) hζ.pow_eq_one (geom5 hζ) (geom5 hξ) K hK
  rw [← hz]
  unfold modelSum
  simp only [pow_statL h5]

/-- **Equidistribution on the model** (item 5(d)): for `α, j ≢ 0` and `K ≡ 2, 3, 4 (mod 5)` the five classes of
`L = αQ(c) + jQ(m)` contain the same number of model tuples of `R₁(K)`. -/
theorem model_equi (α j : ZMod 5) (hα : α ≠ 0) (hj : j ≠ 0) (K : ℕ) (hK : K % 5 = 2 ∨ K % 5 = 3 ∨ K % 5 = 4)
    (v w : ZMod 5) : modelCount K α j v = modelCount K α j w := by
  set μ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hμ : IsPrimitiveRoot μ 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have hsum : ∑ u : ZMod 5, (((modelCount K α j u : ℚ)) : ℂ) * μ ^ u.val = 0 := by
    simp_rw [Rat.cast_natCast, modelCount_cast, ← modelSum_mul]
    rw [← modelSum_sum]
    have e : ∀ c m, ∑ u : ZMod 5, (if statL α j c m = u then (1 : ℂ) else 0) * μ ^ u.val
        = μ ^ (statL α j c m).val := by
      intro c m
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    simp_rw [e]
    exact model_charSum α j hα hj K hK
  exact_mod_cast eq_of_charSum hμ (fun u => (modelCount K α j u : ℚ)) hsum v w

end Pi
