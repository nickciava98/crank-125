import Crank.Words
/-!
Lemmi P e Q (preprint §4.2): forma del prefisso prima del primo blocco libero e del suffisso dopo l'ultimo.
Q segue da P per rovesciamento della parola.
-/
namespace Crank

theorem isCut_iff (c : ℕ) (w : List ℕ) : isCut c w ↔ ∃ A B, w = A ++ B ∧ A.sum = c := by
  constructor
  · intro h
    obtain ⟨A, B, h1, h2, _⟩ := split_at_cut w c h
    exact ⟨A, B, h1, h2⟩
  · rintro ⟨A, B, rfl, rfl⟩
    rw [isCut_append]
    exact Or.inl ⟨le_rfl, isCut_sum A⟩

theorem isCut_reverse (c : ℕ) (w : List ℕ) (hc : c ≤ w.sum) :
    isCut c w.reverse ↔ isCut (w.sum - c) w := by
  rw [isCut_iff, isCut_iff]
  constructor
  · rintro ⟨A, B, h1, h2⟩
    have hw : w = B.reverse ++ A.reverse := by
      rw [← List.reverse_reverse w, h1, List.reverse_append]
    refine ⟨B.reverse, A.reverse, hw, ?_⟩
    have : w.sum = A.sum + B.sum := by rw [hw]; simp [add_comm]
    simp; omega
  · rintro ⟨A, B, h1, h2⟩
    refine ⟨B.reverse, A.reverse, by rw [h1, List.reverse_append], ?_⟩
    have : w.sum = A.sum + B.sum := by rw [h1]; simp
    simp; omega

/-- I tre pezzi di un prefisso: `g 2` con `g ∈ {111, 12, 21}`. -/
def units : List (List ℕ) := [[1, 1, 1, 2], [1, 2, 2], [2, 1, 2]]

/-- Un prefisso del Lemma P: concatenazione di `L` pezzi. -/
def IsPre (L : ℕ) (P : List ℕ) : Prop :=
  ∃ l : List (List ℕ), l.length = L ∧ (∀ u ∈ l, u ∈ units) ∧ P = l.flatten

theorem first_unit (P : List ℕ) (hw : IsWord P) (hs : 5 ≤ P.sum) (h4 : ¬ isCut 4 P) :
    ∃ u ∈ units, ∃ P', P = u ++ P' := by
  rcases P with _ | ⟨a, _ | ⟨b, _ | ⟨c, P⟩⟩⟩
  · simp at hs
  · have := isWord_cons.mp hw; simp at hs; omega
  · have h1 := isWord_cons.mp hw; have h2 := isWord_cons.mp h1.2; simp at hs; omega
  obtain ⟨ha, hw1⟩ := isWord_cons.mp hw
  obtain ⟨hb, hw2⟩ := isWord_cons.mp hw1
  obtain ⟨hc, hw3⟩ := isWord_cons.mp hw2
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · rcases P with _ | ⟨d, P⟩
    · simp at hs
    obtain ⟨hd, _⟩ := isWord_cons.mp hw3
    rcases hd with rfl | rfl
    · exact absurd (by simp [isCut, isCut_zero]) h4
    · exact ⟨[1, 1, 1, 2], by simp [units], P, rfl⟩
  · exact absurd (by simp [isCut, isCut_zero]) h4
  · exact absurd (by simp [isCut, isCut_zero]) h4
  · exact ⟨[1, 2, 2], by simp [units], P, rfl⟩
  · exact absurd (by simp [isCut, isCut_zero]) h4
  · exact ⟨[2, 1, 2], by simp [units], P, rfl⟩
  · exact absurd (by simp [isCut, isCut_zero]) h4
  · exact absurd (by simp [isCut, isCut_zero]) h4

theorem unit_sum : ∀ u ∈ units, u.sum = 5 := by simp [units]

theorem unit_word : ∀ u ∈ units, IsWord u := by simp [units, IsWord]

/-- **Lemma P** (formale). Un prefisso di somma `5L` senza blocchi liberi è una concatenazione di `L` pezzi. -/
theorem lemmaP : ∀ (L : ℕ) (P : List ℕ), IsWord P → P.sum = 5 * L →
    (∀ j < L, ¬ (isCut (5 * j) P ∧ isCut (5 * j + 4) P)) → IsPre L P
  | 0, P, hw, hs, _ => by
    refine ⟨[], rfl, by simp, ?_⟩
    rcases P with _ | ⟨x, P⟩
    · rfl
    · have := isWord_pos hw x (by simp); simp at hs; omega
  | L + 1, P, hw, hs, hf => by
    have h4 : ¬ isCut 4 P := by
      intro h; exact hf 0 (by omega) ⟨isCut_zero P, by simpa using h⟩
    obtain ⟨u, hu, P', rfl⟩ := first_unit P hw (by omega) h4
    have hu5 := unit_sum u hu
    have hw' := (isWord_append.mp hw).2
    have hs' : P'.sum = 5 * L := by simp at hs; omega
    have hf' : ∀ j < L, ¬ (isCut (5 * j) P' ∧ isCut (5 * j + 4) P') := by
      intro j hj ⟨h1, h2⟩
      apply hf (j + 1) (by omega)
      constructor
      · rw [isCut_append]; right; refine ⟨by omega, ?_⟩
        have : 5 * (j + 1) - u.sum = 5 * j := by omega
        rw [this]; exact h1
      · rw [isCut_append]; right; refine ⟨by omega, ?_⟩
        have : 5 * (j + 1) + 4 - u.sum = 5 * j + 4 := by omega
        rw [this]; exact h2
    obtain ⟨l, hl, hlu, rfl⟩ := lemmaP L P' hw' hs' hf'
    exact ⟨u :: l, by simp [hl], by simp; exact ⟨hu, hlu⟩, rfl⟩

/-- Un suffisso del Lemma Q: il rovescio è un prefisso. -/
def IsSuf (m : ℕ) (Q : List ℕ) : Prop := IsPre m Q.reverse

theorem isWord_reverse {w : List ℕ} : IsWord w.reverse ↔ IsWord w := by simp [IsWord]

/-- **Lemma Q** (formale). Un suffisso di somma `5m`, che comincia dopo un taglio `≡ 4` e non ha blocchi liberi,
è il rovescio di un prefisso. I blocchi del suffisso stanno sulle celle locali `5i − 3 … 5i`. -/
theorem lemmaQ (m : ℕ) (Q : List ℕ) (hw : IsWord Q) (hs : Q.sum = 5 * m)
    (hf : ∀ i, 1 ≤ i → i ≤ m → ¬ (isCut (5 * i - 4) Q ∧ isCut (5 * i) Q)) : IsSuf m Q := by
  apply lemmaP m Q.reverse (isWord_reverse.mpr hw) (by simp [hs])
  intro j hj ⟨h1, h2⟩
  rw [isCut_reverse _ _ (by omega), hs] at h1 h2
  apply hf (m - j) (by omega) (by omega)
  constructor
  · have : 5 * (m - j) - 4 = 5 * m - (5 * j + 4) := by omega
    rw [this]; exact h2
  · have : 5 * (m - j) = 5 * m - 5 * j := by omega
    rw [this]; exact h1

end Crank
