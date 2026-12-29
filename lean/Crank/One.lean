import Crank.Two
/-!
Celle a un blocco (classe U, preprint §4.5): valide, tranne i tre contesti delle fusioni, che vengono da
`P ∈ {∅, 1112, 122}` e `Q = (2111)^m`.
-/
namespace Crank

theorem rep_eq (x : List ℕ) : ∀ m : ℕ, rep x m = (List.replicate m x).flatten
  | 0 => rfl
  | m + 1 => by
    rw [rep, List.range_succ, List.flatMap_append, ← rep, rep_eq x m, List.replicate_succ',
      List.flatten_append]
    simp

theorem isSuf_of_flatten (l : List (List ℕ)) (hl : ∀ u ∈ l, u ∈ runits) : IsSuf l.length l.flatten := by
  refine ⟨(l.map List.reverse).reverse, by simp, ?_, by rw [List.reverse_flatten]⟩
  intro v hv
  simp only [List.mem_reverse, List.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  have := hl u hu
  simp only [runits, List.mem_cons, List.mem_nil_iff, or_false] at this
  rcases this with rfl | rfl | rfl <;> simp [units]

def lQ1 (m : ℕ) : List (List ℕ) := List.replicate m [2, 1, 1, 1]
def lQ2 (m : ℕ) : List (List ℕ) := [2, 2, 1] :: List.replicate (m - 1) [2, 1, 1, 1]

theorem lQ1_mem (m : ℕ) : ∀ u ∈ lQ1 m, u ∈ runits := by
  intro u hu; simp [lQ1, List.mem_replicate] at hu; rw [hu.2]; simp [runits]
theorem lQ2_mem (m : ℕ) : ∀ u ∈ lQ2 m, u ∈ runits := by
  intro u hu; simp only [lQ2, List.mem_cons, List.mem_replicate] at hu
  rcases hu with rfl | ⟨_, rfl⟩ <;> simp [runits]

theorem isSuf_Q1 (m : ℕ) : IsSuf m (rep [2, 1, 1, 1] m) := by
  have := isSuf_of_flatten (lQ1 m) (lQ1_mem m); simpa [lQ1, rep_eq] using this

theorem isSuf_Q2 (m : ℕ) (hm : 1 ≤ m) : IsSuf m ([2, 2, 1] ++ rep [2, 1, 1, 1] (m - 1)) := by
  have := isSuf_of_flatten (lQ2 m) (lQ2_mem m)
  have e : (lQ2 m).length = m := by simp [lQ2]; omega
  rw [e] at this; simpa [lQ2, rep_eq] using this

theorem rhoQ_Q1 (m : ℕ) : rhoQ (rep [2, 1, 1, 1] m) = List.replicate m 3 := by
  rw [rep_eq, ← lQ1, rhoQ_suf _ (lQ1_mem m)]
  simp [lQ1, List.flatMap_replicate, blkQ, runs]

theorem rhoQ_Q2 (m : ℕ) : rhoQ ([2, 2, 1] ++ rep [2, 1, 1, 1] (m - 1)) = [0, 1] ++ List.replicate (m - 1) 3 := by
  rw [rep_eq, show [2, 2, 1] ++ (List.replicate (m - 1) [2, 1, 1, 1]).flatten = (lQ2 m).flatten by simp [lQ2],
    rhoQ_suf _ (lQ2_mem m)]
  simp [lQ2, List.flatMap_replicate, blkQ, runs]

/-- I contesti di U non validi. -/
theorem bad_shape (L m : ℕ) (P Q : List ℕ) (hP : IsPre L P) (hQ : IsSuf m Q)
    (hcP : (rhoP P).tail.IsChain (· ≤ ·)) (hcQ : (rhoQ Q).IsChain (· ≤ ·)) (hb : ctxOf P Q ∈ badU) :
    ((P = [] ∧ L = 0) ∨ (P = [1, 1, 1, 2] ∧ L = 1) ∨ (P = [1, 2, 2] ∧ L = 1)) ∧ Q = rep [2, 1, 1, 1] m := by
  have hq : (rhoQ Q).head? = some 1 ∨ (rhoQ Q).head? = some 3 := by
    simp only [badU, ctxOf, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hb
    rcases hb with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> simp [h]
  have hQ3 : Q = rep [2, 1, 1, 1] m := by
    obtain ⟨l, hl, hu, rfl⟩ := isSuf_flatten m Q hQ
    rw [rhoQ_suf l hu] at hcQ hq
    rcases suf_chain l hu hcQ with h | ⟨l', rfl, h⟩
    · have : l = List.replicate m [2, 1, 1, 1] := by rw [List.eq_replicate_iff]; exact ⟨hl, h⟩
      rw [this, rep_eq]
    · have e : ([2, 2, 1] :: l').flatMap blkQ = 0 :: 1 :: l'.flatMap blkQ := by simp [blkQ, runs]
      rw [e] at hq; simp at hq
  refine ⟨?_, hQ3⟩
  have hsP := isPre_sum L P hP
  simp only [badU, ctxOf, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hb
  rcases hb with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
  · left; have : P = [] := by simpa using h1
    subst this; exact ⟨rfl, by simp at hsP; omega⟩
  · left; have : P = [] := by simpa using h1
    subst this; exact ⟨rfl, by simp at hsP; omega⟩
  · right; left
    have hne : P ≠ [] := by simpa using h1
    have ht : (rhoP P).tail = [] := List.getLast?_eq_none_iff.mp h2
    rcases pre_small L P hP hne (by simp [ht]) with rfl | rfl | rfl
    · exact ⟨rfl, by simp at hsP; omega⟩
    · simp [rhoP_tail_122] at ht
    · simp [rhoP_tail_212] at ht
  · right; right
    have hne : P ≠ [] := by simpa using h1
    have h0 : ∀ x ∈ (rhoP P).tail, x = 0 := by
      intro x hx; have := chain_le_last _ hcP x hx 0 h2; omega
    rcases pre_small L P hP hne h0 with rfl | rfl | rfl
    · simp [rhoP_tail_1112] at h2
    · exact ⟨rfl, by simp at hsP; omega⟩
    · simp [rhoP_tail_212] at h2

end Crank
