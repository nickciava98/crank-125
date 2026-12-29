import Pi.Final
import Pi.Conj
/-! # Lemma A, theta form: Propositions C and Δ with Theorem Π

In a commutative ring with `1 + ζ + ζ² + ζ³ + ζ⁴ = 0` and `ζ⁵ = 1` (`ζ = ω^α`, `α ≢ 0`), for `r = 0…3` and every
`N`, the twisted count `Σ ζ^{Q(c)}` over the 5-cores with `8(|κ| + 1) = N` and `Σ i cᵢ ≡ r` equals
`ζ^{v₀} (X + (ζ + ζ⁴) Y)`, `v₀ = 4r mod 5`, with `X`, `Y` integer combinations of the theta coefficients of `phiR`. -/
namespace Pi

open Finset

variable {R : Type*} [CommRing R]

/-- `ζ^{t mod 5}`. -/
def pw (ζ : R) (t : ℤ) : R := ζ ^ (t % 5).toNat

/-- The number of cores of the size and class with `Q(c) ≡ v (mod 5)`. -/
def cnt (N r v : ℤ) : ℤ := ∑ m ∈ coreSet N r, if quad m % 5 = v then 1 else 0

theorem sum_pw (ζ : R) (N r : ℤ) :
    ∑ m ∈ coreSet N r, pw ζ (quad m) =
      (cnt N r 0 : R) + ζ * cnt N r 1 + ζ ^ 2 * cnt N r 2 + ζ ^ 3 * cnt N r 3 + ζ ^ 4 * cnt N r 4 := by
  simp only [cnt, Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have h0 : 0 ≤ quad m % 5 := Int.emod_nonneg _ (by norm_num)
  have h5 : quad m % 5 < 5 := Int.emod_lt_of_pos _ (by norm_num)
  unfold pw
  rcases (show quad m % 5 = 0 ∨ quad m % 5 = 1 ∨ quad m % 5 = 2 ∨ quad m % 5 = 3 ∨ quad m % 5 = 4 by omega) with
    h | h | h | h | h <;> simp [h]

theorem wt_cnt (N r pa na : ℤ) (h : pa ≠ na) :
    ∑ m ∈ coreSet N r, wt pa na (quad m) = cnt N r pa - cnt N r na := by
  simp only [cnt, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  simp only [wt]
  split_ifs <;> omega

theorem cnt_symm (N r v : ℤ) (hv : 0 ≤ v ∧ v < 5) : cnt N r v = cnt N r ((3 * r - v) % 5) := by
  have := cores_conj N r (fun t => if t = v then 1 else 0)
  simp only [cnt]
  rw [this]
  refine sum_congr rfl fun m _ => ?_
  by_cases h1 : (3 * r - quad m) % 5 = v <;> by_cases h2 : quad m % 5 = (3 * r - v) % 5 <;>
    simp only [h1, h2, if_true, if_false] <;> omega

/-- The certificates, as differences of counts (`r`, kind `H`/`G`). -/
theorem cnt_diff (r : ℕ) (isH : Bool) (rels : List (V × ℤ)) (h : certOK r isH rels = true) (N : ℤ)
    (hne : (classes r isH).1 ≠ (classes r isH).2.1) :
    cnt N r (classes r isH).1 - cnt N r (classes r isH).2.1 = (classes r isH).2.2 * theta N (phiR r isH) := by
  rw [← wt_cnt N r _ _ hne]
  exact cores_eq_phiR r isH rels h N

section
variable (ζ : R)

/-- **Lemma A, theta form, r = 0** (`v₀ = 0`). -/
theorem lemmaA0 (N : ℤ) (hc : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    ∑ m ∈ coreSet N 0, pw ζ (quad m) =
      ((theta N (phiR 0 true) : ℤ) : R) + (ζ + ζ ^ 4) * (theta N (phiR 0 false) : R) := by
  have dH := cnt_diff 0 true rels0H cert0H N (by decide)
  have dG := cnt_diff 0 false rels0G cert0G N (by decide)
  rw [show classes 0 true = (0, 2, 1) from rfl] at dH
  rw [show classes 0 false = (1, 2, 1) from rfl] at dG
  norm_num at dH dG
  have s1 := cnt_symm N 0 1 (by norm_num)
  have s2 := cnt_symm N 0 2 (by norm_num)
  norm_num at s1 s2
  have eH : theta N (phiR 0 true) = cnt N 0 0 - cnt N 0 3 := by omega
  have eG : theta N (phiR 0 false) = cnt N 0 4 - cnt N 0 3 := by omega
  rw [sum_pw, eH, eG, s1, s2]
  push_cast
  linear_combination (cnt N 0 3 : R) * hc

/-- **Lemma A, theta form, r = 1** (`v₀ = 4`). -/
theorem lemmaA1 (N : ℤ) (h5 : ζ ^ 5 = 1) (hc : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    ∑ m ∈ coreSet N 1, pw ζ (quad m) =
      ζ ^ 4 * (((theta N (phiR 1 true) : ℤ) : R) + (ζ + ζ ^ 4) * (theta N (phiR 1 false) : R)) := by
  have dH := cnt_diff 1 true rels1H cert1H N (by decide)
  have dG := cnt_diff 1 false rels1G cert1G N (by decide)
  rw [show classes 1 true = (4, 1, 1) from rfl] at dH
  rw [show classes 1 false = (0, 1, 1) from rfl] at dG
  norm_num at dH dG
  have s3 := cnt_symm N 1 3 (by norm_num)
  have s2 := cnt_symm N 1 2 (by norm_num)
  norm_num at s3 s2
  have eH : theta N (phiR 1 true) = cnt N 1 4 - cnt N 1 1 := by omega
  have eG : theta N (phiR 1 false) = cnt N 1 0 - cnt N 1 1 := by omega
  rw [sum_pw, eH, eG, s3, s2]
  push_cast
  linear_combination (cnt N 1 1 : R) * hc - (1 + ζ ^ 3) * ((cnt N 1 0 : R) - cnt N 1 1) * h5

/-- **Lemma A, theta form, r = 2** (`v₀ = 3`). -/
theorem lemmaA2 (N : ℤ) (h5 : ζ ^ 5 = 1) (hc : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    ∑ m ∈ coreSet N 2, pw ζ (quad m) =
      ζ ^ 3 * (-(((theta N (phiR 2 true) : ℤ) : R) + (theta N (phiR 2 false) : R)) -
        (ζ + ζ ^ 4) * (theta N (phiR 2 true) : R)) := by
  have dH := cnt_diff 2 true rels2H cert2H N (by decide)
  have dG := cnt_diff 2 false rels2G cert2G N (by decide)
  rw [show classes 2 true = (4, 0, -1) from rfl] at dH
  rw [show classes 2 false = (3, 4, -1) from rfl] at dG
  norm_num at dH dG
  have s1 := cnt_symm N 2 1 (by norm_num)
  have s2 := cnt_symm N 2 2 (by norm_num)
  norm_num at s1 s2
  have eH : theta N (phiR 2 true) = -(cnt N 2 4 - cnt N 2 0) := by omega
  have eG : theta N (phiR 2 false) = -(cnt N 2 3 - cnt N 2 4) := by omega
  rw [sum_pw, eH, eG, s1, s2]
  push_cast
  linear_combination (cnt N 2 0 : R) * hc - ζ ^ 2 * ((cnt N 2 4 : R) - cnt N 2 0) * h5

/-- **Lemma A, theta form, r = 3** (`v₀ = 2`). -/
theorem lemmaA3 (N : ℤ) (h5 : ζ ^ 5 = 1) (hc : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    ∑ m ∈ coreSet N 3, pw ζ (quad m) =
      ζ ^ 2 * ((((theta N (phiR 3 true) : ℤ) : R) + (theta N (phiR 3 false) : R)) +
        (ζ + ζ ^ 4) * (theta N (phiR 3 true) : R)) := by
  have dH := cnt_diff 3 true rels3H cert3H N (by decide)
  have dG := cnt_diff 3 false rels3G cert3G N (by decide)
  rw [show classes 3 true = (3, 4, 1) from rfl] at dH
  rw [show classes 3 false = (2, 3, 1) from rfl] at dG
  norm_num at dH dG
  have s0 := cnt_symm N 3 0 (by norm_num)
  have s1 := cnt_symm N 3 1 (by norm_num)
  norm_num at s0 s1
  have eH : theta N (phiR 3 true) = cnt N 3 3 - cnt N 3 4 := by omega
  have eG : theta N (phiR 3 false) = cnt N 3 2 - cnt N 3 3 := by omega
  rw [sum_pw, eH, eG, s0, s1]
  push_cast
  linear_combination (cnt N 3 4 : R) * hc - ζ * ((cnt N 3 3 : R) - cnt N 3 4) * h5

end

end Pi
