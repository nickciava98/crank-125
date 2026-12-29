import Pi.TripleZ
/-!
Toward the 5-dissection of `(x;x)(ζ²x;x)(ζ⁻²x;x)`: theta sums over integer intervals.
-/
namespace Triple
open Finset

variable {M : Type*} [AddCommMonoid M]

lemma sum_Icc_split (f : ℤ → M) : ∀ n : ℕ,
    ∑ j ∈ Icc (-(n : ℤ)) n, f j = ∑ j ∈ range (n + 1), f j + ∑ i ∈ range n, f (-((i : ℤ) + 1))
  | 0 => by simp
  | n + 1 => by
    have hI : Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
        = insert ((n + 1 : ℕ) : ℤ) (insert (-((n : ℤ) + 1)) (Icc (-(n : ℤ)) n)) := by
      ext j; simp only [mem_Icc, mem_insert]; push_cast; omega
    have h1 : ((n + 1 : ℕ) : ℤ) ∉ insert (-((n : ℤ) + 1)) (Icc (-(n : ℤ)) n) := by
      simp only [mem_insert, mem_Icc]; push_cast; omega
    have h2 : -((n : ℤ) + 1) ∉ Icc (-(n : ℤ)) n := by simp only [mem_Icc]; omega
    rw [hI, sum_insert h1, sum_insert h2, sum_Icc_split f n,
      sum_range_succ (fun j : ℕ => f j) (n + 1), sum_range_succ (fun i : ℕ => f (-((i : ℤ) + 1))) n]
    push_cast
    abel

/-- Splitting a sum over an interval by residues mod 5. -/
lemma sum_Icc_mod5 (g : ℤ → M) (B : ℕ) :
    ∑ j ∈ Icc (-(5 * B : ℤ)) (5 * B + 4), g j = ∑ s ∈ range 5, ∑ m ∈ Icc (-(B : ℤ)) B, g (5 * m + s) := by
  rw [← sum_product' (range 5) (Icc (-(B : ℤ)) B) (fun s m => g (5 * m + s))]
  symm
  refine sum_nbij' (fun p => 5 * p.2 + p.1) (fun j => ((j % 5).toNat, j / 5)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, mem_range, mem_Icc] at hp ⊢; omega
  · intro j hj
    simp only [mem_product, mem_range, mem_Icc] at hj ⊢; omega
  · intro p hp
    simp only [mem_product, mem_range, mem_Icc] at hp
    ext <;> simp <;> omega
  · intro j _; simp only; omega
  · intro p _; rfl

section dissect
variable {R : Type*} [CommRing R]

/-- `(-1)^m` in `R`. -/
def sg (m : ℤ) : R := ((m.negOnePow : ℤˣ) : ℤ)

lemma sg_neg (m : ℤ) : (sg (-m) : R) = sg m := by simp [sg, Int.negOnePow_neg]
lemma sg_five (m : ℤ) (s : ℤ) : (sg (5 * m + s) : R) = sg m * sg s := by
  simp only [sg, show 5 * m + s = 2 * (2 * m) + (m + s) by ring, Int.negOnePow_add, Int.negOnePow_two_mul,
    one_mul, Units.val_mul, Int.cast_mul]
lemma sg_one : (sg 1 : R) = -1 := by simp [sg]
lemma sg_two : (sg 2 : R) = 1 := by simp [sg, Int.negOnePow_def]
lemma sg_three : (sg 3 : R) = -1 := by simp [sg, Int.negOnePow_def]
lemma sg_four : (sg 4 : R) = 1 := by simp [sg, Int.negOnePow_def]
lemma sg_sub_one (m : ℤ) : (sg (m - 1) : R) = -sg m := by
  simp [sg, Int.negOnePow_sub, show (1 : ℤ).negOnePow = -1 by rfl]

/-- A finitely supported sum: constants come out. -/
lemma fs_mul (c : R) (g : ℤ → R) (t : Finset ℤ) (ht : Function.support g ⊆ t) :
    ∑ᶠ m, c * g m = c * ∑ᶠ m, g m := by
  rw [finsum_eq_sum_of_support_subset _ (s := t), finsum_eq_sum_of_support_subset _ ht, mul_sum]
  exact (Function.support_mul_subset_right _ _).trans ht


variable (ζ : R)

/-- Weight `(-1)^j ζ^{2j}` (exponent reduced mod 5). -/
def W1 (j : ℤ) : R := sg j * ζ ^ ((2 * j) % 5).toNat

/-- Terms of `Σ_j (-1)^j ζ^{2j} x^{j(j-1)/2}` at `x^N` (doubled exponent `j(j-1)`). -/
def F1 (N j : ℤ) : R := if j * (j - 1) = 2 * N then W1 ζ j else 0
/-- Terms of `f(-x¹⁰, -x¹⁵) = Σ_m (-1)^m x^{(25m² - 5m)/2}` at `x^N`. -/
def g10 (N m : ℤ) : R := if 25 * m ^ 2 - 5 * m = 2 * N then sg m else 0
/-- Terms of `x f(-x⁵, -x²⁰) = Σ_m (-1)^m x^{1 + (25m² - 15m)/2}` at `x^N`. -/
def g5 (N m : ℤ) : R := if 25 * m ^ 2 - 15 * m = 2 * (N - 1) then sg m else 0

lemma bound1 {j N : ℤ} (hN : 0 ≤ N) (h : j * (j - 1) = 2 * N) : -N ≤ j ∧ j ≤ N + 1 := by
  constructor <;> nlinarith [sq_nonneg (j + N), sq_nonneg (j - N - 1)]

lemma supp_g10 (N : ℤ) (hN : 0 ≤ N) :
    Function.support (g10 N : ℤ → R) ⊆ ↑(Icc (-(N + 1)) (N + 1)) := by
  intro m hm
  simp only [Function.mem_support, g10, ne_eq, ite_eq_right_iff, not_forall] at hm
  obtain ⟨h, -⟩ := hm
  simp only [coe_Icc, Set.mem_Icc]
  constructor <;> nlinarith [sq_nonneg m]

lemma supp_g5 (N : ℤ) (hN : 0 ≤ N) :
    Function.support (g5 N : ℤ → R) ⊆ ↑(Icc (-(N + 1)) (N + 1)) := by
  intro m hm
  simp only [Function.mem_support, g5, ne_eq, ite_eq_right_iff, not_forall] at hm
  obtain ⟨h, -⟩ := hm
  simp only [coe_Icc, Set.mem_Icc]
  constructor <;> nlinarith [sq_nonneg m]

/-- **5-dissection of `Σ_j (-1)^j ζ^{2j} x^{j(j-1)/2}`**, coefficientwise: it is
`(1 - ζ²) f(-x¹⁰, -x¹⁵) + (ζ⁴ - ζ³) x f(-x⁵, -x²⁰)`; the class `j ≡ 3` cancels in pairs `m ↔ -1 - m`. -/
theorem dissect_theta (N : ℤ) (hN : 0 ≤ N) :
    ∑ᶠ j, F1 ζ N j = (1 - ζ ^ 2) * ∑ᶠ m, g10 N m + (ζ ^ 4 - ζ ^ 3) * ∑ᶠ m, g5 N m := by
  set B : ℕ := N.toNat + 1 with hB
  have hBN : N + 1 ≤ (B : ℤ) := by omega
  -- step 1: a finite sum, split by residues
  have hsupp : Function.support (F1 ζ N) ⊆ ↑(Icc (-(5 * B : ℤ)) (5 * B + 4)) := by
    intro j hj
    simp only [Function.mem_support, F1, ne_eq, ite_eq_right_iff, not_forall] at hj
    obtain ⟨h, -⟩ := hj
    have := bound1 hN h
    simp only [coe_Icc, Set.mem_Icc]; omega
  rw [finsum_eq_sum_of_support_subset _ hsupp, sum_Icc_mod5]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  -- each class back to a finsum
  have hcls : ∀ s : ℕ, s < 5 → ∑ m ∈ Icc (-(B : ℤ)) B, F1 ζ N (5 * m + (s : ℤ)) = ∑ᶠ m, F1 ζ N (5 * m + s) := by
    intro s hs
    symm
    apply finsum_eq_sum_of_support_subset
    intro m hm
    simp only [Function.mem_support, F1, ne_eq, ite_eq_right_iff, not_forall] at hm
    obtain ⟨h, -⟩ := hm
    have := bound1 hN h
    simp only [coe_Icc, Set.mem_Icc]; omega
  rw [hcls 0 (by norm_num), hcls 1 (by norm_num), hcls 2 (by norm_num), hcls 3 (by norm_num),
    hcls 4 (by norm_num)]
  have sg0 : (sg 0 : R) = 1 := by simp [sg]
  -- class 0
  have c0 : ∑ᶠ m, F1 ζ N (5 * m + ((0 : ℕ) : ℤ)) = ∑ᶠ m, g10 N m := by
    congr 1; funext m
    have e : (5 * m + ((0 : ℕ) : ℤ)) * ((5 * m + ((0 : ℕ) : ℤ)) - 1) = 25 * m ^ 2 - 5 * m := by push_cast; ring
    have ex : ((2 * (5 * m + ((0 : ℕ) : ℤ))) % 5).toNat = 0 := by omega
    simp only [F1, g10, W1, e, ex]; rw [sg_five, Nat.cast_zero, sg0, pow_zero, mul_one, mul_one]
  -- class 1
  have c1 : ∑ᶠ m, F1 ζ N (5 * m + ((1 : ℕ) : ℤ)) = -ζ ^ 2 * ∑ᶠ m, g10 N m := by
    rw [← finsum_comp_equiv (Equiv.neg ℤ), ← fs_mul _ _ _ (supp_g10 N hN)]
    congr 1; funext m
    have e : (5 * (Equiv.neg ℤ) m + ((1 : ℕ) : ℤ)) * ((5 * (Equiv.neg ℤ) m + ((1 : ℕ) : ℤ)) - 1)
        = 25 * m ^ 2 - 5 * m := by simp only [Equiv.neg_apply]; push_cast; ring
    have ex : ((2 * (5 * (Equiv.neg ℤ) m + ((1 : ℕ) : ℤ))) % 5).toNat = 2 := by simp only [Equiv.neg_apply]; omega
    simp only [F1, g10, W1, e, ex]
    rw [sg_five, Equiv.neg_apply, sg_neg, Nat.cast_one, sg_one]
    split_ifs <;> ring
  -- class 2
  have c2 : ∑ᶠ m, F1 ζ N (5 * m + ((2 : ℕ) : ℤ)) = ζ ^ 4 * ∑ᶠ m, g5 N m := by
    rw [← finsum_comp_equiv (Equiv.neg ℤ), ← fs_mul _ _ _ (supp_g5 N hN)]
    congr 1; funext m
    have e : ((5 * (Equiv.neg ℤ) m + ((2 : ℕ) : ℤ)) * ((5 * (Equiv.neg ℤ) m + ((2 : ℕ) : ℤ)) - 1) = 2 * N)
        ↔ (25 * m ^ 2 - 15 * m = 2 * (N - 1)) := by
      simp only [Equiv.neg_apply]; push_cast; constructor <;> intro h <;> linarith
    have ex : ((2 * (5 * (Equiv.neg ℤ) m + ((2 : ℕ) : ℤ))) % 5).toNat = 4 := by simp only [Equiv.neg_apply]; omega
    simp only [F1, g5, W1, e, ex]
    rw [sg_five, Equiv.neg_apply, sg_neg, show ((2 : ℕ) : ℤ) = 2 by rfl, sg_two]
    split_ifs <;> ring
  -- class 4
  have c4 : ∑ᶠ m, F1 ζ N (5 * m + ((4 : ℕ) : ℤ)) = -ζ ^ 3 * ∑ᶠ m, g5 N m := by
    rw [← finsum_comp_equiv (Equiv.subRight (1 : ℤ)), ← fs_mul _ _ _ (supp_g5 N hN)]
    congr 1; funext m
    have e : ((5 * (Equiv.subRight (1 : ℤ)) m + ((4 : ℕ) : ℤ)) * ((5 * (Equiv.subRight (1 : ℤ)) m + ((4 : ℕ) : ℤ)) - 1) = 2 * N)
        ↔ (25 * m ^ 2 - 15 * m = 2 * (N - 1)) := by
      simp only [Equiv.subRight_apply]; push_cast; constructor <;> intro h <;> linarith
    have ex : ((2 * (5 * (Equiv.subRight (1 : ℤ)) m + ((4 : ℕ) : ℤ))) % 5).toNat = 3 := by
      simp only [Equiv.subRight_apply]; omega
    simp only [F1, g5, W1, e, ex]
    rw [sg_five, Equiv.subRight_apply, sg_sub_one, show ((4 : ℕ) : ℤ) = 4 by rfl, sg_four]
    split_ifs <;> ring
  -- class 3 cancels in pairs
  have c3 : ∑ᶠ m, F1 ζ N (5 * m + ((3 : ℕ) : ℤ)) = 0 := by
    set h : ℤ → R := fun m => F1 ζ N (5 * m + ((3 : ℕ) : ℤ)) with hh
    let σ : ℤ ≃ ℤ := ⟨fun m => -1 - m, fun m => -1 - m, fun m => by ring, fun m => by ring⟩
    have hσ : ∀ m, h (σ m) = -h m := by
      intro m
      have e : (5 * (-1 - m) + ((3 : ℕ) : ℤ)) * ((5 * (-1 - m) + ((3 : ℕ) : ℤ)) - 1)
          = (5 * m + ((3 : ℕ) : ℤ)) * ((5 * m + ((3 : ℕ) : ℤ)) - 1) := by push_cast; ring
      have ex1 : ((2 * (5 * (-1 - m) + ((3 : ℕ) : ℤ))) % 5).toNat = 1 := by omega
      have ex2 : ((2 * (5 * m + ((3 : ℕ) : ℤ))) % 5).toNat = 1 := by omega
      have s1 : (sg (5 * (-1 - m) + ((3 : ℕ) : ℤ)) : R) = sg m := by
        rw [show 5 * (-1 - m) + ((3 : ℕ) : ℤ) = 5 * (-m - 1) + 3 by push_cast; ring, sg_five, sg_three,
          show -m - 1 = -(m + 1) by ring, sg_neg, show m + 1 = m - 1 + 2 by ring]
        rw [show (sg (m - 1 + 2) : R) = sg (m - 1) by
          simp [sg, Int.negOnePow_add, show (2 : ℤ).negOnePow = 1 by rfl], sg_sub_one]; ring
      have s2 : (sg (5 * m + ((3 : ℕ) : ℤ)) : R) = -sg m := by
        rw [show ((3 : ℕ) : ℤ) = 3 by rfl, sg_five, sg_three]; ring
      simp only [hh, F1, W1, show σ m = -1 - m from rfl]
      rw [e, ex1, ex2, s1, s2]
      split_ifs <;> ring
    set k : ℤ → R := fun m => if 0 ≤ m then h m else 0 with hk
    have hsplit : ∀ m, h m = k m - k (σ m) := by
      intro m
      simp only [hk]
      by_cases hm : 0 ≤ m
      · have : ¬ (0 ≤ σ m) := by change ¬ (0 ≤ -1 - m); omega
        rw [if_pos hm, if_neg this, sub_zero]
      · have : 0 ≤ σ m := by change 0 ≤ -1 - m; omega
        rw [if_neg hm, if_pos this, hσ, zero_sub, neg_neg]
    have hfin : (Function.support h).Finite := by
      refine (Set.finite_Icc (-(N + 1)) (N + 1)).subset ?_
      intro m hm
      simp only [Function.mem_support, hh, F1, ne_eq, ite_eq_right_iff, not_forall] at hm
      obtain ⟨e, -⟩ := hm
      have := bound1 hN e
      simp only [Set.mem_Icc]; push_cast at this; omega
    have hkfin : Function.HasFiniteSupport k := by
      refine hfin.subset ?_
      intro m hm
      rw [Function.mem_support] at hm ⊢
      simp only [hk] at hm
      split_ifs at hm with h0
      · exact hm
      · exact absurd rfl hm
    have hkσfin : Function.HasFiniteSupport (fun m => k (σ m)) := by
      have : Function.support (fun m => k (σ m)) = σ.symm '' Function.support k := by
        ext m; simp only [Function.mem_support, Set.mem_image]
        constructor
        · intro h1; exact ⟨σ m, h1, σ.symm_apply_apply m⟩
        · rintro ⟨y, hy, rfl⟩; rw [Equiv.apply_symm_apply]; exact hy
      unfold Function.HasFiniteSupport; rw [this]; exact hkfin.image _
    rw [show h = fun m => k m - k (σ m) from funext hsplit]
    rw [finsum_sub_distrib hkfin hkσfin, finsum_comp_equiv σ, sub_self]
  rw [c0, c1, c2, c3, c4]
  ring
end dissect
end Triple
