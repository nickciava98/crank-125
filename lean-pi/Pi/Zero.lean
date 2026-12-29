import Pi.LemmaA
import PiFast.Zero
/-! # The component `A₄ = 0` of `conj:Adiss` (GKS 1990, Theorem 2), on the n-vectors

Two certificates with right-hand side zero (`scripts/k81/cert_r4{H,G}.json`): `θ_N(φ_L) = 0` for the classes
`(2, 3)` and `(1, 2)` of `Q(c) mod 5` on the vectors with `Σ i cᵢ ≡ 4`. With the conjugation `N_{4,v} = N_{4,2-v}` the five
counts are equal, so `Σ ζ^{Q(c)} = 0` when `1 + ζ + … + ζ⁴ = 0`. -/
namespace Pi
open Finset

theorem deltaZ_shift (isH : Bool) (y w : V) : deltaZ isH (shift y w) = deltaZ isH y := by
  simp only [deltaZ, phiL, shift, emod20_shift]

theorem theta_deltaZ_zero (isH : Bool) (rels : List (V × ℤ)) (h : certOKZ isH rels = true) (N : ℤ) :
    theta N (deltaZ isH) = 0 := by
  simp only [certOKZ, Bool.and_eq_true] at h
  have hH : H (deltaZ isH) = H (R rels) :=
    funext (H_eq_of_checkD (deltaZ_shift isH) (R_shift rels) h.2)
  have e1 := theta_H N (deltaZ isH)
  have e2 := theta_H N (R rels)
  rw [hH] at e1
  rw [theta_R N rels h.1] at e2
  rw [G_length] at e1 e2
  omega

theorem cert4H : certOKZ true rels4H = true := by
  native_decide

theorem cert4G : certOKZ false rels4G = true := by
  native_decide

theorem cnt4_eq (N : ℤ) (isH : Bool) (rels : List (V × ℤ)) (h : certOKZ isH rels = true) :
    cnt N 4 (classes4 isH).1 = cnt N 4 (classes4 isH).2 := by
  have e := cores_eq_theta N 4 (classes4 isH).1 (classes4 isH).2
  have hz := theta_deltaZ_zero isH rels h N
  have hne : (classes4 isH).1 ≠ (classes4 isH).2 := by cases isH <;> decide
  rw [wt_cnt N 4 _ _ hne] at e
  have hz' : theta N (phiL 4 (classes4 isH).1 (classes4 isH).2) = 0 := hz
  omega

/-- **`A₄ = 0` on the n-vectors** (GKS 1990, Theorem 2): in a commutative ring with `1 + ζ + ζ² + ζ³ + ζ⁴ = 0`, for every
`N` the sum of `ζ^{Q(c)}` over the vectors with `8(|κ| + 1) = N` and `Σ i cᵢ ≡ 4 (mod 5)` is `0`. -/
theorem lemmaA4 {S : Type*} [CommRing S] (ζ : S) (N : ℤ) (hc : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    ∑ m ∈ coreSet N 4, pw ζ (quad m) = 0 := by
  have hH := cnt4_eq N true rels4H cert4H
  have hG := cnt4_eq N false rels4G cert4G
  simp only [classes4, if_true, if_false, Bool.false_eq_true, ↓reduceIte] at hH hG
  have s0 := cnt_symm N 4 0 (by norm_num)
  have s4 := cnt_symm N 4 4 (by norm_num)
  norm_num at s0 s4
  rw [sum_pw, s0, s4, hG, hH]
  linear_combination (cnt N 4 3 : S) * hc

end Pi
