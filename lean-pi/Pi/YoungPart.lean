import Mathlib
/-! # Young diagrams of size `n` are the partitions of `n`

The bridge between Mathlib's `YoungDiagram` (where the abacus, the cores, Littlewood's decomposition, Garvan's cell and
Propositions AB, B, D live in this project) and `Nat.Partition` (where `Pi.coeff_invE` counts `p(n)`): row lengths ↔
parts. `youngEquivPartition n`, and `natCard_young`: the number of Young diagrams of size `n` is `p(n)`. -/
namespace Abacus

open YoungDiagram

/-- The parts sorted non-increasingly. -/
def sortedParts (s : Multiset ℕ) : List ℕ := s.sort (· ≥ ·)

lemma sortedParts_sortedGE (s : Multiset ℕ) : (sortedParts s).SortedGE :=
  (Multiset.pairwise_sort s (· ≥ ·)).sortedGE

lemma coe_sortedParts (s : Multiset ℕ) : ((sortedParts s : List ℕ) : Multiset ℕ) = s := Multiset.sort_eq _ _

lemma mem_sortedParts {s : Multiset ℕ} {x : ℕ} : x ∈ sortedParts s ↔ x ∈ s := by
  rw [← Multiset.mem_coe, coe_sortedParts]

lemma ofRowLens_congr {w₁ w₂ : List ℕ} (h₁ : w₁.SortedGE) (h₂ : w₂.SortedGE) (h : w₁ = w₂) :
    ofRowLens w₁ h₁ = ofRowLens w₂ h₂ := by
  subst h
  rfl

/-- **Young diagrams of size `n` ≃ partitions of `n`**: row lengths ↔ parts. -/
def youngEquivPartition (n : ℕ) : {μ : YoungDiagram // μ.card = n} ≃ n.Partition where
  toFun μ := ⟨(μ.1.rowLens : Multiset ℕ), fun h => μ.1.pos_of_mem_rowLens _ (Multiset.mem_coe.1 h),
    by rw [Multiset.sum_coe, sum_rowLens_eq_card, μ.2]⟩
  invFun p := ⟨ofRowLens (sortedParts p.parts) (sortedParts_sortedGE _), by
    rw [← sum_rowLens_eq_card, rowLens_ofRowLens_eq_self (fun x hx => p.parts_pos (mem_sortedParts.1 hx)),
      ← Multiset.sum_coe, coe_sortedParts, p.parts_sum]⟩
  left_inv μ := by
    apply Subtype.ext
    have h : sortedParts (μ.1.rowLens : Multiset ℕ) = μ.1.rowLens :=
      List.Perm.eq_of_sortedGE (sortedParts_sortedGE _) μ.1.rowLens_sorted
        (Multiset.coe_eq_coe.1 (coe_sortedParts _))
    exact (ofRowLens_congr (sortedParts_sortedGE _) μ.1.rowLens_sorted h).trans ofRowLens_to_rowLens_eq_self
  right_inv p := by
    obtain ⟨parts, hpos, hsum⟩ := p
    simp only [Nat.Partition.mk.injEq]
    rw [rowLens_ofRowLens_eq_self (fun x hx => hpos (mem_sortedParts.1 hx)), coe_sortedParts]

/-- The number of Young diagrams of size `n` is `p(n)`. -/
theorem natCard_young (n : ℕ) : Nat.card {μ : YoungDiagram // μ.card = n} = Fintype.card n.Partition := by
  rw [Nat.card_congr (youngEquivPartition n), Nat.card_eq_fintype_card]

/-- So the Young diagrams of size `n` form a finite type. -/
noncomputable instance (n : ℕ) : Fintype {μ : YoungDiagram // μ.card = n} :=
  Fintype.ofEquiv _ (youngEquivPartition n).symm

end Abacus
