import Pi.FreeStat
import Pi.YoungPart
import Pi.PropD
/-! # A 5-tuple of Young diagrams as `(T, π)`: the parts common to the five components

Item 5(a) of the README list, first half. A Young diagram is its multiset of parts (`ms`, inverse `ofMS`). For a
5-tuple `Q`, `π` is the multiset of the parts common to the five components (`piM`, the intersection, that is the
minimum of the multiplicities) and `T_i = Q_i − π` (`TM`); `tup Q` is `T` as the vector of multiplicities of
`Pi/Free.lean`, `supp Q` its part sizes. Then `Q_i = T_i + π`, no part size is in all five `T_i`, and the size and
`Σ_i i|Q_i|` of `Q` are those of `T` up to `5|π|` and `10|π|`. -/
namespace Diag

open Finset YoungDiagram Abacus

/-- The parts of a Young diagram. -/
def ms (μ : YoungDiagram) : Multiset ℕ := (μ.rowLens : Multiset ℕ)

lemma ms_pos (μ : YoungDiagram) : ∀ x ∈ ms μ, 0 < x := fun x hx => μ.pos_of_mem_rowLens x (Multiset.mem_coe.1 hx)

lemma sum_ms (μ : YoungDiagram) : (ms μ).sum = μ.card := by
  rw [ms, Multiset.sum_coe, sum_rowLens_eq_card]

/-- The Young diagram with the positive elements of `m` as parts. -/
def ofMS (m : Multiset ℕ) : YoungDiagram :=
  ofRowLens (sortedParts (m.filter (0 < ·))) (sortedParts_sortedGE _)

lemma ms_ofMS (m : Multiset ℕ) : ms (ofMS m) = m.filter (0 < ·) := by
  rw [ms, ofMS, rowLens_ofRowLens_eq_self (fun x hx => (Multiset.mem_filter.1 (mem_sortedParts.1 hx)).2),
    coe_sortedParts]

lemma ms_ofMS_pos {m : Multiset ℕ} (h : ∀ x ∈ m, 0 < x) : ms (ofMS m) = m := by
  rw [ms_ofMS, Multiset.filter_eq_self.2 h]

lemma ms_inj {μ ν : YoungDiagram} (h : ms μ = ms ν) : μ = ν := by
  have e : ∀ μ : YoungDiagram, sortedParts (ms μ) = μ.rowLens := fun μ =>
    List.Perm.eq_of_sortedGE (sortedParts_sortedGE _) μ.rowLens_sorted (Multiset.coe_eq_coe.1 (coe_sortedParts _))
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change μ.rowLens = ν.rowLens
  rw [← e μ, ← e ν, h]

lemma ofMS_ms (μ : YoungDiagram) : ofMS (ms μ) = μ := ms_inj (ms_ofMS_pos (ms_pos μ))

lemma card_ofMS {m : Multiset ℕ} (h : ∀ x ∈ m, 0 < x) : (ofMS m).card = m.sum := by
  rw [← sum_ms, ms_ofMS_pos h]

/-- `π`: the parts common to the five components (minimum of the multiplicities). -/
def piM (Q : Fin 5 → YoungDiagram) : Multiset ℕ := ms (Q 0) ∩ ms (Q 1) ∩ ms (Q 2) ∩ ms (Q 3) ∩ ms (Q 4)

/-- `T_i = Q_i − π`. -/
def TM (Q : Fin 5 → YoungDiagram) (i : Fin 5) : Multiset ℕ := ms (Q i) - piM Q

/-- `T` as a vector of multiplicities. -/
def tup (Q : Fin 5 → YoungDiagram) : Free.Tup := fun n i => (TM Q (toFin i)).count n

/-- The part sizes of `T`. -/
def supp (Q : Fin 5 → YoungDiagram) : Finset ℕ := univ.biUnion (fun i => (TM Q i).toFinset)

lemma piM_le (Q : Fin 5 → YoungDiagram) (i : Fin 5) : piM Q ≤ ms (Q i) := by
  unfold piM
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · exact Multiset.inter_le_left.trans (Multiset.inter_le_left.trans (Multiset.inter_le_left.trans
      Multiset.inter_le_left))
  · exact Multiset.inter_le_left.trans (Multiset.inter_le_left.trans (Multiset.inter_le_left.trans
      Multiset.inter_le_right))
  · exact Multiset.inter_le_left.trans (Multiset.inter_le_left.trans Multiset.inter_le_right)
  · exact Multiset.inter_le_left.trans Multiset.inter_le_right
  · exact Multiset.inter_le_right

lemma ms_eq (Q : Fin 5 → YoungDiagram) (i : Fin 5) : ms (Q i) = TM Q i + piM Q :=
  (tsub_add_cancel_of_le (piM_le Q i)).symm

lemma count_piM (Q : Fin 5 → YoungDiagram) (n : ℕ) : (piM Q).count n =
    min (min (min (min ((ms (Q 0)).count n) ((ms (Q 1)).count n)) ((ms (Q 2)).count n)) ((ms (Q 3)).count n))
      ((ms (Q 4)).count n) := by
  simp only [piM, Multiset.count_inter]

lemma sum_zmod5 {M : Type*} [AddCommMonoid M] (f : ZMod 5 → M) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five (fun i : Fin 5 => f i)

lemma toFin_cast (a : Fin 5) : toFin (a : ZMod 5) = a := by fin_cases a <;> rfl

@[simp] lemma toFin_0 : toFin 0 = 0 := rfl
@[simp] lemma toFin_1 : toFin 1 = 1 := rfl
@[simp] lemma toFin_2 : toFin 2 = 2 := rfl
@[simp] lemma toFin_3 : toFin 3 = 3 := rfl
@[simp] lemma toFin_4 : toFin 4 = 4 := rfl

lemma exists_zero (Q : Fin 5 → YoungDiagram) (n : ℕ) : ∃ i, tup Q n i = 0 := by
  by_contra h
  push Not at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [tup, TM, Multiset.count_sub, count_piM, toFin_0, toFin_1, toFin_2, toFin_3, toFin_4] at h0 h1 h2 h3 h4
  change _ ≠ 0 at h0 h1 h2 h3 h4
  omega

lemma pos_of_mem_TM {Q : Fin 5 → YoungDiagram} {i : Fin 5} {x : ℕ} (hx : x ∈ TM Q i) : 0 < x :=
  ms_pos _ x (Multiset.mem_of_le (tsub_le_self) hx)

lemma pos_of_mem_piM {Q : Fin 5 → YoungDiagram} {x : ℕ} (hx : x ∈ piM Q) : 0 < x :=
  ms_pos _ x (Multiset.mem_of_le (piM_le Q 0) hx)

lemma mem_supp {Q : Fin 5 → YoungDiagram} {n : ℕ} : n ∈ supp Q ↔ ∃ i : Fin 5, n ∈ TM Q i := by
  simp [supp]

lemma tup_ne_zero_iff (Q : Fin 5 → YoungDiagram) (n : ℕ) : tup Q n ≠ 0 ↔ n ∈ supp Q := by
  rw [mem_supp, Ne, funext_iff]
  push Not
  constructor
  · rintro ⟨i, hi⟩; exact ⟨toFin i, Multiset.count_ne_zero.1 hi⟩
  · rintro ⟨i, hi⟩; exact ⟨(i : ZMod 5), by simp only [tup, toFin_cast]; exact Multiset.count_ne_zero.2 hi⟩

lemma subset_supp (Q : Fin 5 → YoungDiagram) (i : Fin 5) : (TM Q i).toFinset ⊆ supp Q := fun x hx => by
  simp only [supp, mem_biUnion, mem_univ, true_and]; exact ⟨i, hx⟩

lemma sum_TM (Q : Fin 5 → YoungDiagram) (i : Fin 5) : (TM Q i).sum = ∑ n ∈ supp Q, n * (TM Q i).count n := by
  rw [Finset.sum_multiset_count_of_subset _ (supp Q) (subset_supp Q i)]
  simp only [smul_eq_mul, mul_comm]

lemma card_Q (Q : Fin 5 → YoungDiagram) (i : Fin 5) : (Q i).card = (TM Q i).sum + (piM Q).sum := by
  rw [← sum_ms, ms_eq Q i, Multiset.sum_add]

lemma comp_eq (Q : Fin 5 → YoungDiagram) (i : ZMod 5) : Free.comp (supp Q) (tup Q) i = (TM Q (toFin i)).sum := by
  rw [sum_TM]; rfl

lemma tsize_eq (Q : Fin 5 → YoungDiagram) : tsize Q = Free.size (supp Q) (tup Q) + 5 * (piM Q).sum := by
  rw [Free.size_eq_comp, sum_zmod5]
  simp only [comp_eq]
  unfold tsize
  rw [Fin.sum_univ_five]
  simp only [card_Q, toFin_0, toFin_1, toFin_2, toFin_3, toFin_4]
  ring

lemma wsum_eq (Q : Fin 5 → YoungDiagram) : ((wsum Q : ℤ) : ZMod 5) = Free.wsum (supp Q) (tup Q) := by
  unfold wsum Free.wsum
  rw [sum_zmod5, Fin.sum_univ_five]
  simp only [comp_eq, card_Q, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add]
  have e1 : (((1 : Fin 5) : ℕ) : ZMod 5) = 1 := rfl
  have e2 : (((2 : Fin 5) : ℕ) : ZMod 5) = 2 := rfl
  have e3 : (((3 : Fin 5) : ℕ) : ZMod 5) = 3 := rfl
  have e4 : (((4 : Fin 5) : ℕ) : ZMod 5) = 4 := rfl
  simp only [Fin.val_zero, Nat.cast_zero, e1, e2, e3, e4, toFin_0, toFin_1, toFin_2, toFin_3, toFin_4]
  have h10 : (10 : ZMod 5) = 0 := by decide
  linear_combination ((piM Q).sum : ZMod 5) * h10

/-- `Fin 5 → ZMod 5`, the identity. -/
def ofFin (a : Fin 5) : ZMod 5 := a

@[simp] lemma toFin_ofFin (a : Fin 5) : toFin (ofFin a) = a := rfl
@[simp] lemma ofFin_toFin (a : ZMod 5) : ofFin (toFin a) = a := rfl
@[simp] lemma ofFin_0 : ofFin 0 = 0 := rfl
@[simp] lemma ofFin_1 : ofFin 1 = 1 := rfl
@[simp] lemma ofFin_2 : ofFin 2 = 2 := rfl
@[simp] lemma ofFin_3 : ofFin 3 = 3 := rfl
@[simp] lemma ofFin_4 : ofFin 4 = 4 := rfl

lemma count_TM (Q : Fin 5 → YoungDiagram) (i : Fin 5) (n : ℕ) : (TM Q i).count n = tup Q n (ofFin i) := rfl

/-- **`T` lies in the set `X` of Lemma `lem:free`** when it has at least two part sizes. -/
theorem tup_mem_X {Q : Fin 5 → YoungDiagram} (h2 : 2 ≤ (supp Q).card) (h5 : ¬ 5 ∣ tsize Q)
    (hw : ((wsum Q : ℤ) : ZMod 5) = 0) : tup Q ∈ Free.X (supp Q) := by
  refine ⟨fun n => tup_ne_zero_iff Q n, fun n hn => ?_, fun n _ => exists_zero Q n, h2, fun hd => h5 ?_,
    by rw [← wsum_eq]; exact hw⟩
  · obtain ⟨i, hi⟩ := mem_supp.1 hn; exact pos_of_mem_TM hi
  · rw [tsize_eq]; omega

lemma mem_parts {S : Finset ℕ} {T : Free.Tup} {i : ZMod 5} {x : ℕ} (hx : x ∈ Free.parts S T i) : x ∈ S := by
  obtain ⟨n, hn, hxn⟩ := Multiset.mem_sum.1 hx
  rw [Multiset.eq_of_mem_replicate hxn]; exact hn

lemma count_parts_not {S : Finset ℕ} {T : Free.Tup} {i : ZMod 5} {n : ℕ} (hn : n ∉ S) :
    (Free.parts S T i).count n = 0 :=
  Multiset.count_eq_zero.2 fun h => hn (mem_parts h)

/-- The conditions of `X` that the reconstruction uses (any number of part sizes). -/
def W (S : Finset ℕ) (T : Free.Tup) : Prop :=
  (∀ n, T n ≠ 0 ↔ n ∈ S) ∧ (∀ n ∈ S, 0 < n) ∧ (∀ n ∈ S, ∃ i, T n i = 0)

lemma W_of_X {S : Finset ℕ} {T : Free.Tup} (h : T ∈ Free.X S) : W S T := ⟨h.1, h.2.1, h.2.2.1⟩

/-- The 5-tuple with `T_i = T'_i` (parts of sizes in `S`) and the common parts `π`. -/
def rebuild (S : Finset ℕ) (T' : Free.Tup) (π : Multiset ℕ) (i : Fin 5) : YoungDiagram :=
  ofMS (Free.parts S T' (ofFin i) + π)

section rebuild
variable {S : Finset ℕ} {T' : Free.Tup} {π : Multiset ℕ}

lemma ms_rebuild (hT : W S T') (hπ : ∀ x ∈ π, 0 < x) (i : Fin 5) :
    ms (rebuild S T' π i) = Free.parts S T' (ofFin i) + π := by
  refine ms_ofMS_pos fun x hx => ?_
  rcases Multiset.mem_add.1 hx with h | h
  · exact hT.2.1 x (mem_parts h)
  · exact hπ x h

lemma inter_parts_zero (hT : W S T') :
    Free.parts S T' 0 ∩ Free.parts S T' 1 ∩ Free.parts S T' 2 ∩ Free.parts S T' 3 ∩ Free.parts S T' 4 = 0 := by
  ext n
  simp only [Multiset.count_inter, Multiset.count_zero]
  by_cases hn : n ∈ S
  · simp only [Free.count_parts S T' _ hn]
    obtain ⟨i, hi⟩ := hT.2.2 n hn
    have key : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    rcases key i with rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [count_parts_not hn]; rfl

lemma piM_rebuild (hT : W S T') (hπ : ∀ x ∈ π, 0 < x) : piM (rebuild S T' π) = π := by
  unfold piM
  simp only [ms_rebuild hT hπ]
  rw [← Multiset.inter_add_distrib, ← Multiset.inter_add_distrib, ← Multiset.inter_add_distrib,
    ← Multiset.inter_add_distrib]
  simp only [ofFin_0, ofFin_1, ofFin_2, ofFin_3, ofFin_4]
  rw [inter_parts_zero hT, zero_add]

lemma TM_rebuild (hT : W S T') (hπ : ∀ x ∈ π, 0 < x) (i : Fin 5) :
    TM (rebuild S T' π) i = Free.parts S T' (ofFin i) := by
  rw [TM, ms_rebuild hT hπ, piM_rebuild hT hπ, add_tsub_cancel_right]

lemma tup_rebuild (hT : W S T') (hπ : ∀ x ∈ π, 0 < x) : tup (rebuild S T' π) = T' := by
  funext n i
  rw [tup, TM_rebuild hT hπ, ofFin_toFin]
  by_cases hn : n ∈ S
  · exact Free.count_parts S T' i hn
  · rw [count_parts_not hn]
    have : T' n = 0 := by by_contra h; exact hn ((hT.1 n).1 h)
    rw [this]; rfl

lemma supp_rebuild (hT : W S T') (hπ : ∀ x ∈ π, 0 < x) : supp (rebuild S T' π) = S := by
  ext n
  rw [← tup_ne_zero_iff, tup_rebuild hT hπ]
  exact hT.1 n

lemma tsize_rebuild (hT : W S T') (hπ : ∀ x ∈ π, 0 < x) :
    tsize (rebuild S T' π) = Free.size S T' + 5 * π.sum := by
  rw [tsize_eq, supp_rebuild hT hπ, tup_rebuild hT hπ, piM_rebuild hT hπ]

lemma wsum_rebuild (hT : W S T') (hπ : ∀ x ∈ π, 0 < x) :
    ((wsum (rebuild S T' π) : ℤ) : ZMod 5) = Free.wsum S T' := by
  rw [wsum_eq, supp_rebuild hT hπ, tup_rebuild hT hπ]

lemma rebuild_self (Q : Fin 5 → YoungDiagram) : rebuild (supp Q) (tup Q) (piM Q) = Q := by
  funext i
  apply ms_inj
  have hp : ∀ x ∈ piM Q, 0 < x := fun x hx => pos_of_mem_piM hx
  rw [rebuild, ms_ofMS, ms_eq Q i]
  rw [Multiset.filter_eq_self.2 fun x hx => ?_]
  · congr 1
    ext n
    rw [count_TM]
    by_cases hn : n ∈ supp Q
    · exact Free.count_parts _ _ _ hn
    · rw [count_parts_not hn]
      have : tup Q n = 0 := by by_contra h; exact hn ((tup_ne_zero_iff Q n).1 h)
      rw [this]; rfl
  · rcases Multiset.mem_add.1 hx with h | h
    · obtain ⟨n, hn, hxn⟩ := Multiset.mem_sum.1 h
      rw [Multiset.eq_of_mem_replicate hxn]
      obtain ⟨j, hj⟩ := mem_supp.1 hn
      exact pos_of_mem_TM hj
    · exact hp x h

/-- A 5-tuple is determined by `π` and `T`. -/
lemma eq_of_tup {Q Q' : Fin 5 → YoungDiagram} (hπ : piM Q = piM Q') (ht : tup Q = tup Q') : Q = Q' := by
  have hs : supp Q = supp Q' := by ext n; rw [← tup_ne_zero_iff, ← tup_ne_zero_iff, ht]
  rw [← rebuild_self Q, ← rebuild_self Q', hs, ht, hπ]

end rebuild

end Diag
