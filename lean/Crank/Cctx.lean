import Crank.Units
import Crank.Sig
/-!
**Lemma C** (preprint §4.2), formale: i contesti `(P vuoto, e, Q vuoto, q)` di una cella con una parola ordinata
stanno fra i 25 di `ctxs`; i tre contesti di U non validi vengono da `P ∈ {∅, 1112, 122}` e `Q = (2111)^m`.
-/
namespace Crank

theorem rhoP_pre (l : List (List ℕ)) (hl : ∀ u ∈ l, u ∈ units) (hne : l ≠ []) :
    rhoP l.flatten = l.flatMap blkP := by
  have hP : l.flatten ≠ [] := by
    obtain ⟨u, l', rfl⟩ := List.exists_cons_of_ne_nil hne
    have := hl u (by simp)
    simp only [units, List.mem_cons, List.mem_nil_iff, or_false] at this
    rcases this with rfl | rfl | rfl <;> simp
  simp [rhoP, hP, runs_pre l hl]

theorem rhoQ_suf (l : List (List ℕ)) (hl : ∀ u ∈ l, u ∈ runits) :
    rhoQ l.flatten = l.flatMap blkQ := by
  by_cases hQ : l.flatten = []
  · have : l.flatMap blkQ = [] := by
      rw [List.flatten_eq_nil_iff] at hQ
      rw [List.flatMap_eq_nil_iff]
      intro u hu
      have := hl u hu
      rw [hQ u hu] at this
      simp [runits] at this
    simp [rhoQ, hQ, this]
  · simp [rhoQ, hQ, runs_suf l hl]

theorem blkP_vals : ∀ u ∈ units, ∀ x ∈ blkP u, x = 0 ∨ x = 1 ∨ x = 3 := by
  simp [units, blkP, runs]
theorem blkQ_vals : ∀ u ∈ runits, ∀ x ∈ blkQ u, x = 0 ∨ x = 1 ∨ x = 3 := by
  simp [runits, blkQ, runs]

theorem chain_append_iff (A B : List ℕ) :
    (A ++ B).IsChain (· ≤ ·) ↔ A.IsChain (· ≤ ·) ∧ B.IsChain (· ≤ ·) ∧
      ∀ x ∈ A.getLast?, ∀ y ∈ B.head?, x ≤ y := List.isChain_append

/-- Lemma C, parte 2: un suffisso con le code non decrescenti è `(2111)^m` o `221 (2111)^(m-1)`. -/
theorem suf_chain : ∀ l : List (List ℕ), (∀ u ∈ l, u ∈ runits) → (l.flatMap blkQ).IsChain (· ≤ ·) →
    (∀ u ∈ l, u = [2, 1, 1, 1]) ∨ ∃ l', l = [2, 2, 1] :: l' ∧ ∀ u ∈ l', u = [2, 1, 1, 1]
  | [], _, _ => Or.inl (by simp)
  | u :: l, hl, hc => by
    rw [List.flatMap_cons, chain_append_iff] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    have ih := suf_chain l (fun v hv => hl v (by simp [hv])) h2
    have hu := hl u (by simp)
    simp only [runits, List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · rcases ih with ih | ⟨l', rfl, hl'⟩
      · left; intro v hv; rcases List.mem_cons.mp hv with rfl | hv; rfl; exact ih v hv
      · simp [blkQ, runs] at h3
    · rcases ih with ih | ⟨l', rfl, hl'⟩
      · right; exact ⟨l, rfl, ih⟩
      · simp [blkQ, runs] at h3
    · simp [blkQ, runs] at h1

theorem chain_le_last : ∀ (l : List ℕ), l.IsChain (· ≤ ·) → ∀ x ∈ l, ∀ z ∈ l.getLast?, x ≤ z
  | [], _, x, hx, _, _ => by simp at hx
  | [a], _, x, hx, z, hz => by simp at hx hz; omega
  | a :: b :: l, hc, x, hx, z, hz => by
    rw [List.isChain_cons_cons] at hc
    have ih := chain_le_last (b :: l) hc.2
    have hz' : z ∈ (b :: l).getLast? := by simpa [List.getLast?_cons_cons] using hz
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans hc.1 (ih b (by simp) z hz')
    · exact ih x hx z hz'

theorem blkP_ne : ∀ u ∈ units, ∃ x ∈ blkP u, x ≠ 0 := by
  simp [units, blkP, runs]

/-- Lemma C, parte 1, nei due contesti di U non validi con `P ≠ ∅`. -/
theorem pre_small (L : ℕ) (P : List ℕ) (hP : IsPre L P) (hne : P ≠ [])
    (h0 : ∀ x ∈ (rhoP P).tail, x = 0) : P = [1, 1, 1, 2] ∨ P = [1, 2, 2] ∨ P = [2, 1, 2] := by
  obtain ⟨l, _, hu, rfl⟩ := hP
  have hl : l ≠ [] := by rintro rfl; simp at hne
  rw [rhoP_pre l hu hl] at h0
  obtain ⟨u, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  have hu0 := hu u (by simp)
  have hl' : l' = [] := by
    rcases l' with _ | ⟨v, l''⟩
    · rfl
    · exfalso
      obtain ⟨x, hx, hx0⟩ := blkP_ne v (hu v (by simp))
      apply hx0
      apply h0
      simp only [List.flatMap_cons]
      have hb : blkP u ≠ [] := by
        simp only [units, List.mem_cons, List.mem_nil_iff, or_false] at hu0
        rcases hu0 with rfl | rfl | rfl <;> simp [blkP, runs]
      obtain ⟨b, B, hB⟩ := List.exists_cons_of_ne_nil hb
      rw [hB]; simp [hx]
  subst hl'
  simp only [units, List.mem_cons, List.mem_nil_iff, or_false] at hu0
  rcases hu0 with rfl | rfl | rfl <;> simp

theorem rhoP_tail_1112 : (rhoP [1, 1, 1, 2]).tail = [] := by decide
theorem rhoP_tail_122 : (rhoP [1, 2, 2]).tail = [0] := by decide
theorem rhoP_tail_212 : (rhoP [2, 1, 2]).tail = [1] := by decide

/-- Valori delle corse chiuse di un prefisso. -/
theorem pre_vals (L : ℕ) (P : List ℕ) (hP : IsPre L P) : ∀ x ∈ (rhoP P).tail, x = 0 ∨ x = 1 ∨ x = 3 := by
  obtain ⟨l, _, hu, rfl⟩ := hP
  intro x hx
  by_cases hl : l = []
  · subst hl; simp [rhoP] at hx
  rw [rhoP_pre l hu hl] at hx
  obtain ⟨u, hu', hx'⟩ := List.mem_flatMap.mp (List.mem_of_mem_tail hx)
  exact blkP_vals u (hu u hu') x hx'

theorem suf_vals (m : ℕ) (Q : List ℕ) (hQ : IsSuf m Q) : ∀ x ∈ rhoQ Q, x = 0 ∨ x = 1 ∨ x = 3 := by
  obtain ⟨l, _, hu, rfl⟩ := isSuf_flatten m Q hQ
  intro x hx
  rw [rhoQ_suf l hu] at hx
  obtain ⟨u, hu', hx'⟩ := List.mem_flatMap.mp hx
  exact blkQ_vals u (hu u hu') x hx'

/-- Il contesto di `P ++ X ++ Q`. -/
def ctxOf (P Q : List ℕ) : Bool × Option ℕ × Bool × Option ℕ :=
  (P.isEmpty, (rhoP P).tail.getLast?, Q.isEmpty, (rhoQ Q).head?)

theorem ctxOf_mem (L m : ℕ) (P Q : List ℕ) (hP : IsPre L P) (hQ : IsSuf m Q) : ctxOf P Q ∈ ctxs := by
  have hp := pre_vals L P hP
  have hq := suf_vals m Q hQ
  unfold ctxOf
  have e1 : P = [] ∨ (P.isEmpty = false ∧ ((rhoP P).tail.getLast? = none ∨ (rhoP P).tail.getLast? = some 0 ∨
      (rhoP P).tail.getLast? = some 1 ∨ (rhoP P).tail.getLast? = some 3)) := by
    by_cases h : P = []
    · left; exact h
    · right; refine ⟨by simpa using h, ?_⟩
      rcases hx : (rhoP P).tail.getLast? with _ | x
      · left; rfl
      · have := hp x (List.mem_of_getLast? hx)
        rcases this with rfl | rfl | rfl <;> simp
  have e2 : Q = [] ∨ (Q.isEmpty = false ∧ ((rhoQ Q).head? = some 0 ∨ (rhoQ Q).head? = some 1 ∨
      (rhoQ Q).head? = some 3)) := by
    by_cases h : Q = []
    · left; exact h
    · right; refine ⟨by simpa using h, ?_⟩
      rcases hx : (rhoQ Q).head? with _ | x
      · exfalso
        obtain ⟨l, _, hu, rfl⟩ := isSuf_flatten m Q hQ
        rw [rhoQ_suf l hu, List.head?_eq_none_iff, List.flatMap_eq_nil_iff] at hx
        have hl : l ≠ [] := by rintro rfl; simp at h
        obtain ⟨u, l', rfl⟩ := List.exists_cons_of_ne_nil hl
        have h1 := hx u (by simp)
        have := hu u (by simp)
        simp only [runits, List.mem_cons, List.mem_nil_iff, or_false] at this
        rcases this with rfl | rfl | rfl <;> simp [blkQ, runs] at h1
      · have := hq x (List.mem_of_head? hx)
        rcases this with rfl | rfl | rfl <;> simp
  rcases e1 with rfl | ⟨h1, h1'⟩ <;> rcases e2 with rfl | ⟨h2, h2'⟩
  · decide
  · simp only [List.isEmpty_nil, rhoP_nil, List.tail_nil, List.getLast?_nil, h2]
    rcases h2' with h | h | h <;> rw [h] <;> decide
  · simp only [List.isEmpty_nil, rhoQ_nil, List.head?_nil, h1]
    rcases h1' with h | h | h | h <;> rw [h] <;> decide
  · simp only [h1, h2]
    rcases h1' with h | h | h | h <;> rcases h2' with h' | h' | h' <;> rw [h, h'] <;> decide

end Crank
