import Mathlib
import L15Fast.Table
/-! # L15: correctness of the weighted tables -/
namespace L15

theorem getD_modify {α : Type} (xs : Array α) (i y : Nat) (f : α → α) (d : α) :
    (xs.modify i f).getD y d = if i = y ∧ i < xs.size then f (xs.getD y d) else xs.getD y d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h1 : i = y
  · subst h1
    by_cases h2 : i < xs.size
    · simp [h2]
    · simp [h2, Array.getElem?_eq_none (Nat.le_of_not_lt h2)]
  · simp [h1, Ne.symm h1]

theorem size_bump (Q x w : Nat) (tab : Array Nat) : (bump Q x w tab).size = tab.size := by simp [bump]

theorem getD_bump (Q x w : Nat) (tab : Array Nat) (y : Nat) :
    (bump Q x w tab).getD y 0 = if x = y ∧ x < tab.size then (tab.getD y 0 + w) % Q else tab.getD y 0 := by
  simp only [bump, getD_modify]

theorem size_bumpAll (Q : Nat) (x w : Nat → Nat) : ∀ k (acc : Array (Array Nat)), (bumpAll Q x w acc k).size = acc.size
  | 0, _ => rfl
  | k + 1, acc => by rw [bumpAll, size_bumpAll Q x w k]; simp

theorem getD_bumpAll (Q : Nat) (x w : Nat → Nat) : ∀ k (acc : Array (Array Nat)) (t : Nat),
    (bumpAll Q x w acc k).getD t #[] =
      if t < k ∧ t < acc.size then bump Q (x t) (w t) (acc.getD t #[]) else acc.getD t #[]
  | 0, acc, t => by simp [bumpAll]
  | k + 1, acc, t => by
    rw [bumpAll, getD_bumpAll Q x w k, getD_modify]
    simp only [Array.size_modify]
    by_cases h1 : t = k
    · subst h1; simp
    · by_cases h2 : t < k
      · simp [h2, Ne.symm h1, Nat.le_of_lt h2]
      · have : ¬ t < k + 1 := by omega
        simp [h2, this, Ne.symm h1]

/-- One partition: add its weights `wt a t` at its index `ix a` in the `K` tables. -/
def stepT {β : Type} (Q K : Nat) (ix : β → Nat → Nat) (wt : β → Nat → Nat) (acc : Array (Array Nat)) (a : β) :
    Array (Array Nat) := bumpAll Q (ix a) (wt a) acc K

theorem size_stepT {β : Type} (Q K : Nat) (ix : β → Nat → Nat) (wt : β → Nat → Nat) (acc : Array (Array Nat)) (a : β) :
    (stepT Q K ix wt acc a).size = acc.size := size_bumpAll _ _ _ _ _

theorem getD_stepT {β : Type} (Q K : Nat) (ix : β → Nat → Nat) (wt : β → Nat → Nat) (acc : Array (Array Nat)) (a : β)
    (t y : Nat) (ht : t < K) (hK : acc.size = K) (hy : y < (acc.getD t #[]).size) :
    ((stepT Q K ix wt acc a).getD t #[]).size = (acc.getD t #[]).size ∧
    ((stepT Q K ix wt acc a).getD t #[]).getD y 0 =
      if ix a t = y then ((acc.getD t #[]).getD y 0 + wt a t) % Q else (acc.getD t #[]).getD y 0 := by
  rw [stepT, getD_bumpAll, if_pos ⟨ht, hK ▸ ht⟩, size_bump, getD_bump]
  refine ⟨rfl, ?_⟩
  by_cases h : ix a t = y
  · subst h; rw [if_pos ⟨rfl, hy⟩, if_pos rfl]
  · rw [if_neg (fun h' => h h'.1), if_neg h]

/-- **The tables after a fold**: entry `y` of table `t` is the sum of the weights of the items of index `y`, mod `Q`. -/
theorem fold_stepT {β : Type} (Q K N : Nat) (ix : β → Nat → Nat) (wt : β → Nat → Nat) (hQ : 0 < Q) :
    ∀ (L : List β) (acc : Array (Array Nat)), acc.size = K → (∀ t < K, (acc.getD t #[]).size = N) →
      (∀ t < K, ∀ y < N, (acc.getD t #[]).getD y 0 < Q) →
      (L.foldl (stepT Q K ix wt) acc).size = K ∧
      ∀ t < K, ((L.foldl (stepT Q K ix wt) acc).getD t #[]).size = N ∧ ∀ y < N,
        ((L.foldl (stepT Q K ix wt) acc).getD t #[]).getD y 0 =
          (((acc.getD t #[]).getD y 0) + ((L.filter (fun a => ix a t = y)).map (fun a => wt a t)).sum) % Q
  | [], acc, hK, hN, hlt => by
    refine ⟨hK, fun t ht => ⟨hN t ht, fun y hy => ?_⟩⟩
    simp only [List.foldl_nil, List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (hlt t ht y hy)).symm
  | a :: L, acc, hK, hN, hlt => by
    have hK' : (stepT Q K ix wt acc a).size = K := by rw [size_stepT, hK]
    have hN' : ∀ t < K, ((stepT Q K ix wt acc a).getD t #[]).size = N := fun t ht => by
      rw [stepT, getD_bumpAll, if_pos ⟨ht, hK ▸ ht⟩, size_bump]; exact hN t ht
    have hlt' : ∀ t < K, ∀ y < N, ((stepT Q K ix wt acc a).getD t #[]).getD y 0 < Q := by
      intro t ht y hy
      rw [(getD_stepT Q K ix wt acc a t y ht hK (by rw [hN t ht]; exact hy)).2]
      split
      · exact Nat.mod_lt _ hQ
      · exact hlt t ht y hy
    obtain ⟨h1, h2⟩ := fold_stepT Q K N ix wt hQ L (stepT Q K ix wt acc a) hK' hN' hlt'
    refine ⟨h1, fun t ht => ⟨(h2 t ht).1, fun y hy => ?_⟩⟩
    rw [List.foldl_cons, (h2 t ht).2 y hy, (getD_stepT Q K ix wt acc a t y ht hK (by rw [hN t ht]; exact hy)).2,
      List.filter_cons]
    by_cases h : ix a t = y
    · simp only [h, ite_true, decide_true, List.map_cons, List.sum_cons]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    · simp [h]

end L15
