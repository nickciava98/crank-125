import Mathlib
import Pi.PropD
/-! # Proposition `prop:B`: the rotation statistic on the non-constant part of `B`

* `const_of_rot_fix`: a 5-tuple fixed by a non-trivial rotation is constant (5 is prime);
* `rotStat`: the rotation statistic of the article (paragraph after Remark `rem:C125rule`), `k⁻¹ Σ_{i : Q_i = S*} i`
  with `S*` the lexicographically smallest component (partitions as non-increasing tuples) and `k` its multiplicity;
  computable, no choice; `rotStat_rot`: `rotStat (rot c Q) = rotStat Q − c` for non-constant `Q`;
* `rotFibreEquiv`: on the part of `B` with `Q` not constant, `(κ'', Q) ↦ (κ'', rot (−c) Q)` is a bijection between the
  fibres `rotStat = v` and `rotStat = v + c`. -/
namespace Abacus

open Finset Pi

/-- A constant 5-tuple. -/
def IsConst (Q : Fin 5 → YoungDiagram) : Prop := ∀ i j, Q i = Q j

lemma const_of_rot_fix {Q : Fin 5 → YoungDiagram} {c : ZMod 5} (hc : c ≠ 0) (h : rot c Q = Q) : IsConst Q := by
  have h' : ∀ i, Q (i + toFin c) = Q i := fun i => congrFun h i
  have e0 := h' 0; have e1 := h' 1; have e2 := h' 2; have e3 := h' 3; have e4 := h' 4
  have hs : ∀ i, Q i = Q 0 := by
    fin_cases c
    · exact absurd rfl hc
    all_goals
      simp only [toFin] at e0 e1 e2 e3 e4
      intro i
      fin_cases i <;> simp_all
  intro i j
  rw [hs i, hs j]

lemma rot_const {Q : Fin 5 → YoungDiagram} (c : ZMod 5) (h : IsConst Q) : IsConst (rot c Q) :=
  fun _ _ => h _ _

lemma rot_inj_of_not_const {P : Fin 5 → YoungDiagram} (hP : ¬IsConst P) {a b : ZMod 5}
    (h : rot a P = rot b P) : a = b := by
  have : rot (a - b) P = P := by
    have := congrArg (rot (-b)) h
    rw [rot_rot, rot_rot, neg_add_cancel, rot_zero] at this
    rw [sub_eq_neg_add]; exact this
  by_contra hab
  exact hP (const_of_rot_fix (sub_ne_zero.2 hab) this)

lemma rowLens_inj {μ ν : YoungDiagram} (h : μ.rowLens = ν.rowLens) : μ = ν :=
  YoungDiagram.equivListRowLens.injective (Subtype.ext h)

/-- The components as non-increasing lists of row lengths (the article's order on partitions is the lexicographic
order of these lists, a proper prefix being smaller). -/
def rows (Q : Fin 5 → YoungDiagram) (i : Fin 5) : List ℕ := (Q i).rowLens

/-- The lexicographically smallest component `S*`. -/
def minRow (Q : Fin 5 → YoungDiagram) : List ℕ :=
  (univ.image (rows Q)).min' ⟨rows Q 0, mem_image_of_mem _ (mem_univ 0)⟩

/-- The positions of `S*`. -/
def minSet (Q : Fin 5 → YoungDiagram) : Finset (Fin 5) := univ.filter (fun i => rows Q i = minRow Q)

/-- **The rotation statistic** of the article: `k⁻¹ Σ_{i : S_i = S*} i mod 5`, `k` the multiplicity of `S*`. -/
def rotStat (Q : Fin 5 → YoungDiagram) : ZMod 5 :=
  ((minSet Q).card : ZMod 5)⁻¹ * ∑ i ∈ minSet Q, ((i : ℕ) : ZMod 5)

lemma rows_rot (c : ZMod 5) (Q : Fin 5 → YoungDiagram) (i : Fin 5) : rows (rot c Q) i = rows Q (i + toFin c) := rfl

lemma minRow_le (Q : Fin 5 → YoungDiagram) (i : Fin 5) : minRow Q ≤ rows Q i :=
  min'_le _ _ (mem_image_of_mem _ (mem_univ i))

lemma exists_minRow (Q : Fin 5 → YoungDiagram) : ∃ i, rows Q i = minRow Q := by
  have h := min'_mem (univ.image (rows Q)) ⟨rows Q 0, mem_image_of_mem _ (mem_univ 0)⟩
  obtain ⟨i, _, hi⟩ := mem_image.1 h
  exact ⟨i, hi⟩

lemma minRow_rot (c : ZMod 5) (Q : Fin 5 → YoungDiagram) : minRow (rot c Q) = minRow Q := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_minRow Q
    have := minRow_le (rot c Q) (i - toFin c)
    rwa [rows_rot, sub_add_cancel, hi] at this
  · obtain ⟨i, hi⟩ := exists_minRow (rot c Q)
    rw [← hi, rows_rot]
    exact minRow_le Q _

lemma sum_minSet_rot (c : ZMod 5) (Q : Fin 5 → YoungDiagram) (f : Fin 5 → ZMod 5) :
    ∑ i ∈ minSet (rot c Q), f i = ∑ j ∈ minSet Q, f (j - toFin c) := by
  unfold minSet
  rw [sum_filter, sum_filter, minRow_rot]
  exact Fintype.sum_equiv (Equiv.addRight (toFin c)) _ _ (fun i => by simp only [Equiv.coe_addRight, add_sub_cancel_right]; rfl)

lemma card_minSet_rot (c : ZMod 5) (Q : Fin 5 → YoungDiagram) :
    ((minSet (rot c Q)).card : ZMod 5) = (minSet Q).card := by
  have h := sum_minSet_rot c Q (fun _ => 1)
  simpa using h

lemma card_minSet_ne {Q : Fin 5 → YoungDiagram} (hQ : ¬IsConst Q) : ((minSet Q).card : ZMod 5) ≠ 0 := by
  have h1 : 1 ≤ (minSet Q).card := by
    obtain ⟨i, hi⟩ := exists_minRow Q
    exact card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  have h2 : (minSet Q).card ≠ 5 := by
    intro h5
    have hall : minSet Q = univ := eq_univ_of_card _ (by rw [h5]; rfl)
    apply hQ
    intro i j
    have hi := (mem_filter.1 (hall ▸ mem_univ i : i ∈ minSet Q)).2
    have hj := (mem_filter.1 (hall ▸ mem_univ j : j ∈ minSet Q)).2
    exact rowLens_inj (hi.trans hj.symm)
  have h3 : (minSet Q).card ≤ 5 := (card_le_univ _).trans (by simp)
  rw [Ne, ZMod.natCast_eq_zero_iff]
  omega

/-- The rotation statistic decreases by `c` under the rotation `Q_i ↦ Q_{i+c}`. -/
theorem rotStat_rot {Q : Fin 5 → YoungDiagram} (hQ : ¬IsConst Q) (c : ZMod 5) :
    rotStat (rot c Q) = rotStat Q - c := by
  unfold rotStat
  rw [card_minSet_rot, sum_minSet_rot]
  simp only [val_sub_cast, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hk := card_minSet_ne hQ
  field_simp

/-- The non-constant part of `B`, fibre `rotStat = v`. -/
def BncFibre (M : ℕ) (v : ZMod 5) : Type :=
  {p : SetB M // ¬IsConst p.1.2 ∧ rotStat p.1.2 = v}

/-- `(κ'', Q) ↦ (κ'', rot c Q)` on `B`. -/
def rotB {M : ℕ} (c : ZMod 5) (p : SetB M) : SetB M :=
  ⟨(p.1.1, rot c p.1.2), p.2.1, by
    have := tsize_rot c p.1.2
    unfold tsize at this
    exact ⟨by rw [this]; exact p.2.2.1, by rw [this]; exact p.2.2.2⟩⟩

lemma rotB_rotB {M : ℕ} (c d : ZMod 5) (p : SetB M) : rotB c (rotB d p) = rotB (c + d) p := by
  apply Subtype.ext
  simp only [rotB, rot_rot]

lemma rotB_zero {M : ℕ} (p : SetB M) : rotB 0 p = p := by
  apply Subtype.ext
  simp only [rotB, rot_zero]

/-- **The rotation statistic is equidistributed on the non-constant part of `B`**: rotation by `c` is a bijection
between the fibres `v` and `v + c`. -/
def rotFibreEquiv (M : ℕ) (v c : ZMod 5) : BncFibre M v ≃ BncFibre M (v + c) where
  toFun p := ⟨rotB (-c) p.1, fun h => p.2.1 (by
      have := rot_const c h
      simpa [rotB, rot_rot, rot_zero] using this), by
    simp only [rotB]; rw [rotStat_rot p.2.1, p.2.2]; ring⟩
  invFun p := ⟨rotB c p.1, fun h => p.2.1 (by
      have := rot_const (-c) h
      simpa [rotB, rot_rot, rot_zero] using this), by
    simp only [rotB]; rw [rotStat_rot p.2.1, p.2.2]; ring⟩
  left_inv p := by
    apply Subtype.ext
    simp only [rotB_rotB, add_neg_cancel, rotB_zero]
  right_inv p := by
    apply Subtype.ext
    simp only [rotB_rotB, neg_add_cancel, rotB_zero]

end Abacus
