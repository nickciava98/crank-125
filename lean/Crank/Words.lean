import Crank.LemmaB
/-!
Parole come liste di lettere 1 e 2: caratterizzazione di `wordsOf`, `takeSum` su concatenazioni, scomposizione di una
parola intorno a un blocco libero e ai due blocchi di una cella.
-/
namespace Crank

/-- Lettere 1 o 2. -/
def IsWord (w : List ℕ) : Prop := ∀ x ∈ w, x = 1 ∨ x = 2

theorem isWord_nil : IsWord [] := by simp [IsWord]

theorem isWord_append {u v : List ℕ} : IsWord (u ++ v) ↔ IsWord u ∧ IsWord v := by
  simp only [IsWord, List.mem_append]
  constructor
  · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 x hx
    · exact h2 x hx

theorem isWord_cons {x : ℕ} {w : List ℕ} : IsWord (x :: w) ↔ (x = 1 ∨ x = 2) ∧ IsWord w := by
  simp [IsWord]

theorem mem_wordsOf : ∀ (n : ℕ) (w : List ℕ), w ∈ wordsOf n ↔ IsWord w ∧ w.sum = n
  | 0, w => by
    simp only [wordsOf, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨isWord_nil, rfl⟩
    · rintro ⟨h1, h2⟩
      rcases w with _ | ⟨x, w⟩
      · rfl
      · rcases isWord_cons.mp h1 with ⟨hx | hx, _⟩ <;> simp at h2 <;> omega
  | 1, w => by
    simp only [wordsOf, List.mem_singleton]
    constructor
    · rintro rfl; simp [IsWord]
    · rintro ⟨h1, h2⟩
      rcases w with _ | ⟨x, w⟩
      · simp at h2
      · rcases isWord_cons.mp h1 with ⟨hx | hx, hw⟩
        · subst hx
          rcases w with _ | ⟨y, w⟩
          · rfl
          · rcases isWord_cons.mp hw with ⟨hy | hy, _⟩ <;> simp at h2 <;> omega
        · simp at h2; omega
  | n + 2, w => by
    simp only [wordsOf, List.mem_append, List.mem_map]
    rw [show n + 2 = (n + 1) + 1 from rfl]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · rw [mem_wordsOf (n + 1)] at hv
        exact ⟨isWord_cons.mpr ⟨Or.inl rfl, hv.1⟩, by simp [hv.2]; omega⟩
      · rw [mem_wordsOf n] at hv
        exact ⟨isWord_cons.mpr ⟨Or.inr rfl, hv.1⟩, by simp [hv.2]; omega⟩
    · rintro ⟨h1, h2⟩
      rcases w with _ | ⟨x, w⟩
      · simp at h2
      · rcases isWord_cons.mp h1 with ⟨hx | hx, hw⟩
        · left; refine ⟨w, (mem_wordsOf (n + 1) w).mpr ⟨hw, ?_⟩, by rw [hx]⟩
          simp at h2; omega
        · right; refine ⟨w, (mem_wordsOf n w).mpr ⟨hw, ?_⟩, by rw [hx]⟩
          simp at h2; omega

theorem isWord_pos {w : List ℕ} (h : IsWord w) : ∀ x ∈ w, 0 < x := by
  intro x hx; rcases h x hx with rfl | rfl <;> omega

theorem takeSum_append_of_le : ∀ (u v : List ℕ) (c : ℕ), (∀ x ∈ u, 0 < x) → u.sum ≤ c →
    takeSum c (u ++ v) = (u ++ (takeSum (c - u.sum) v).1, (takeSum (c - u.sum) v).2)
  | [], v, c, _, _ => by simp
  | x :: u, v, c, hp, hs => by
    have hx : 0 < x := hp x (by simp)
    have hc : c ≠ 0 := by simp at hs; omega
    have ih := takeSum_append_of_le u v (c - x) (fun y hy => hp y (by simp [hy])) (by simp at hs; omega)
    simp only [List.cons_append, takeSum, hc, ite_false, ih, List.sum_cons]
    have : c - x - u.sum = c - (x + u.sum) := by omega
    rw [this]

theorem takeSum_zero (v : List ℕ) : takeSum 0 v = ([], v) := by
  cases v <;> simp [takeSum]

theorem takeSum_exact (u v : List ℕ) (hp : ∀ x ∈ u, 0 < x) :
    takeSum u.sum (u ++ v) = (u, v) := by
  rw [takeSum_append_of_le u v u.sum hp le_rfl, Nat.sub_self, takeSum_zero]; simp

/-- Se `c` è un taglio di `w`, `w` si spezza in un prefisso di somma `c` e il resto. -/
theorem split_at_cut (w : List ℕ) (c : ℕ) (h : isCut c w) :
    ∃ A B, w = A ++ B ∧ A.sum = c ∧ takeSum c w = (A, B) :=
  ⟨(takeSum c w).1, (takeSum c w).2, (takeSum_append c w).symm, takeSum_sum c w h, rfl⟩

/-- Scomposizione intorno a un blocco libero. -/
theorem split_free (k : ℕ) (w : List ℕ) (hw : IsWord w) (j : ℕ) (hj : j ∈ free k w) :
    ∃ A f R, w = A ++ f ++ R ∧ A.sum = 5 * j ∧ f.sum = 4 ∧
      ∀ g : List ℕ, (∀ x ∈ g, 0 < x) → refill w j g = A ++ g ++ R := by
  simp only [free, List.mem_filter, decide_eq_true_eq, mem_cuts] at hj
  obtain ⟨_, h0, h4⟩ := hj
  obtain ⟨A, rest, hw1, hA, ht⟩ := split_at_cut w (5 * j) h0
  have h4' : isCut 4 rest := by
    rw [hw1, isCut_append, hA] at h4
    rcases h4 with ⟨h, _⟩ | ⟨_, h⟩
    · omega
    · simpa using h
  obtain ⟨f, R, hr, hf, ht2⟩ := split_at_cut rest 4 h4'
  refine ⟨A, f, R, by rw [hw1, hr, List.append_assoc], hA, hf, fun g _ => ?_⟩
  simp only [refill, ht, ht2]

end Crank
