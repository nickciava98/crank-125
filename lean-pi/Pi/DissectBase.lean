import Pi.DissectProd
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.AdjoinRoot
/-!
`dissect_Q3` in every commutative ring with `1 + ζ + ζ² + ζ³ + ζ⁴ = 0`, by change of base from `ℤ[t]/Φ₅`.
-/
namespace Triple
open Finset Polynomial

/-- `Φ₅ = 1 + X + X² + X³ + X⁴` over `ℤ`. -/
noncomputable abbrev phi5 : ℤ[X] := cyclotomic 5 ℤ

/-- `ℤ[t]/Φ₅`. -/
abbrev Z5 := AdjoinRoot phi5

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma phi5_eq : phi5 = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
  rw [phi5, cyclotomic_prime]; simp [sum_range_succ]

instance : IsDomain Z5 :=
  AdjoinRoot.isDomain_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp (cyclotomic.irreducible (by norm_num)))

lemma root_sum : (1 + AdjoinRoot.root phi5 + AdjoinRoot.root phi5 ^ 2 + AdjoinRoot.root phi5 ^ 3
    + AdjoinRoot.root phi5 ^ 4 : Z5) = 0 := by
  have h : AdjoinRoot.mk phi5 (1 + X + X ^ 2 + X ^ 3 + X ^ 4) = 0 := by
    rw [← phi5_eq]; exact AdjoinRoot.mk_self
  simp only [map_add, map_one, map_pow, AdjoinRoot.mk_X] at h
  exact h

lemma root_ne_one : (AdjoinRoot.root phi5 : Z5) ≠ 1 := by
  intro h
  have h2 : AdjoinRoot.mk phi5 (X - C 1) = 0 := by
    rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, h]; simp
  rw [AdjoinRoot.mk_eq_zero] at h2
  have := natDegree_le_of_dvd h2 (X_sub_C_ne_zero 1)
  rw [natDegree_cyclotomic, natDegree_X_sub_C, Nat.totient_prime (by norm_num)] at this
  norm_num at this

lemma root_pow5 : (AdjoinRoot.root phi5 : Z5) ^ 5 = 1 := by
  linear_combination (AdjoinRoot.root phi5 - 1) * root_sum

lemma map_Q3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ζ : R) (n : ℕ) :
    (Q3 ζ n).map φ = Q3 (φ ζ) n := by
  simp [Q3, Polynomial.map_prod]

/-- **5-dissection of `(x;x)(ζ²x;x)(ζ⁻²x;x)`**, truncated, in every commutative ring with `1 + ζ + … + ζ⁴ = 0`. -/
theorem dissect_Q3_ring {R : Type*} [CommRing R] (ζ : R) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0)
    (N n : ℕ) (hN : 1 ≤ N) (hn : 2 * N + 2 ≤ n) :
    (Q3 ζ n).coeff N = (((P25 10 n).coeff N : ℤ) : R) + (ζ + ζ ^ 4) * (((P25 5 n).coeff (N - 1) : ℤ) : R) := by
  have hev : phi5.eval₂ (Int.castRingHom R) ζ = 0 := by
    rw [phi5_eq]; simp only [eval₂_add, eval₂_one, eval₂_X, eval₂_X_pow]; exact hs
  set φ : Z5 →+* R := AdjoinRoot.lift (Int.castRingHom R) ζ hev
  have hφ : φ (AdjoinRoot.root phi5) = ζ := AdjoinRoot.lift_root hev
  have h := congrArg φ (dissect_Q3 (AdjoinRoot.root phi5) root_pow5 root_ne_one N n hN hn)
  rw [← coeff_map, map_Q3, hφ] at h
  rw [h]
  simp [hφ]

section fifth
variable {R : Type*} [CommRing R]

/-- `∏_{i<5} (1 - ζ^i y) = 1 - y⁵` when `1 + ζ + … + ζ⁴ = 0`. -/
lemma prod_fifth (ζ y : R) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    (1 - y) * (1 - ζ * y) * (1 - ζ ^ 2 * y) * (1 - ζ ^ 3 * y) * (1 - ζ ^ 4 * y) = 1 - y ^ 5 := by
  linear_combination (-y + y ^ 5 + ζ * y ^ 2 - ζ * y ^ 5 + ζ ^ 3 * y ^ 2 - ζ ^ 3 * y ^ 3 - ζ ^ 5 * y ^ 3
    + ζ ^ 5 * y ^ 5 + ζ ^ 6 * y ^ 4 - ζ ^ 6 * y ^ 5) * hs

/-- Truncated `(ζx;x)_∞ (ζ⁴x;x)_∞`. -/
noncomputable def D2 (ζ : R) (n : ℕ) : R[X] :=
  ∏ k ∈ range n, ((1 - Polynomial.C ζ * X ^ (k + 1)) * (1 - Polynomial.C (ζ ^ 4) * X ^ (k + 1)))

/-- **`(x;x)(ζ²x;x)(ζ⁻²x;x) · (ζx;x)(ζ⁻¹x;x) = (x⁵;x⁵)`**, truncated: the identity behind
`1/((ζx;x)(ζ⁻¹x;x)) = (x;x)(ζ²x;x)(ζ⁻²x;x)/(x⁵;x⁵)`. -/
theorem Q3_mul_D2 (ζ : R) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (n : ℕ) :
    Q3 ζ n * D2 ζ n = ∏ k ∈ range n, (1 - X ^ (5 * (k + 1)) : R[X]) := by
  rw [Q3, D2, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  have hsC : (1 + Polynomial.C ζ + Polynomial.C ζ ^ 2 + Polynomial.C ζ ^ 3 + Polynomial.C ζ ^ 4 : R[X]) = 0 := by
    have := congrArg Polynomial.C hs
    simpa only [map_add, map_one, map_pow, map_zero] using this
  have := prod_fifth (Polynomial.C ζ) (X ^ (k + 1) : R[X]) hsC
  simp only [map_pow]
  rw [pow_mul, show (X ^ 5) ^ (k + 1) = (X ^ (k + 1)) ^ 5 by ring, ← this]
  ring
end fifth
end Triple
