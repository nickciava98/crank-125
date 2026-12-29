import Crank.Defs
namespace Crank

/-- `c` è un taglio di `w`. -/
def isCut : ℕ → List ℕ → Prop
  | c, [] => c = 0
  | c, x :: w => c = 0 ∨ (x ≤ c ∧ isCut (c - x) w)

theorem mem_scanl (w : List ℕ) : ∀ (s c : ℕ),
    c ∈ w.scanl (· + ·) s ↔ s ≤ c ∧ isCut (c - s) w := by
  induction w with
  | nil => intro s c; simp [isCut]; omega
  | cons x w ih =>
    intro s c
    rw [List.scanl_cons, List.mem_cons, ih]
    simp only [isCut]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · subst h; simp
      · refine ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩
        have : c - s - x = c - (s + x) := by omega
        rw [this]; exact h2
    · rintro ⟨h1, h | ⟨h2, h3⟩⟩
      · left; omega
      · right; refine ⟨by omega, ?_⟩
        have : c - (s + x) = c - s - x := by omega
        rw [this]; exact h3

theorem mem_cuts (w : List ℕ) (c : ℕ) : c ∈ cuts w ↔ isCut c w := by
  rw [cuts, mem_scanl]; simp

theorem isCut_le : ∀ (u : List ℕ) (c : ℕ), isCut c u → c ≤ u.sum
  | [], c, h => by simp [isCut] at h; omega
  | x :: u, c, h => by
    rcases h with h | ⟨h1, h2⟩
    · omega
    · have := isCut_le u _ h2; simp; omega

theorem isCut_sum : ∀ (u : List ℕ), isCut u.sum u
  | [] => rfl
  | x :: u => by
    by_cases h : x + u.sum = 0
    · left; simpa using h
    · right; refine ⟨by simp, ?_⟩; simpa using isCut_sum u

theorem isCut_zero : ∀ (u : List ℕ), isCut 0 u
  | [] => rfl
  | _ :: _ => Or.inl rfl

theorem isCut_append : ∀ (u v : List ℕ) (c : ℕ),
    isCut c (u ++ v) ↔ (c ≤ u.sum ∧ isCut c u) ∨ (u.sum ≤ c ∧ isCut (c - u.sum) v)
  | [], v, c => by
    simp only [isCut, List.sum_nil, Nat.sub_zero]
    constructor
    · intro h; right; exact ⟨Nat.zero_le _, h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · subst h; exact isCut_zero v
      · exact h
  | x :: u, v, c => by
    have ih := isCut_append u v (c - x)
    simp only [List.cons_append, isCut, List.sum_cons]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · left; exact ⟨by omega, Or.inl h⟩
      · rcases ih.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · left; exact ⟨by omega, Or.inr ⟨h1, h4⟩⟩
        · right; refine ⟨by omega, ?_⟩
          have : c - (x + u.sum) = c - x - u.sum := by omega
          rw [this]; exact h4
    · rintro (⟨h1, h | ⟨h2, h3⟩⟩ | ⟨h1, h2⟩)
      · left; exact h
      · right; exact ⟨h2, ih.mpr (Or.inl ⟨by omega, h3⟩)⟩
      · by_cases hc : c = 0
        · left; exact hc
        · right; refine ⟨by omega, ih.mpr (Or.inr ⟨by omega, ?_⟩)⟩
          have : c - x - u.sum = c - (x + u.sum) := by omega
          rw [this]; exact h2

theorem isCut_mid (A X R : List ℕ) (c : ℕ) (h : c ≤ A.sum ∨ A.sum + X.sum ≤ c) :
    isCut c (A ++ X ++ R) ↔
      (c ≤ A.sum ∧ isCut c A) ∨ (A.sum + X.sum ≤ c ∧ isCut (c - (A.sum + X.sum)) R) := by
  rw [isCut_append (A ++ X) R c, isCut_append A X c, List.sum_append]
  have hA := isCut_sum A
  have hX := isCut_sum X
  have hX0 := isCut_zero X
  have hR0 := isCut_zero R
  rcases h with h | h
  · constructor
    · rintro (⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨h1, h2⟩)
      · left; exact ⟨h, h2⟩
      · left; refine ⟨h, ?_⟩; have : c = A.sum := by omega
        rw [this]; exact hA
      · right; exact ⟨h1, h2⟩
    · rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨by omega, Or.inl ⟨h, h2⟩⟩
      · right; exact ⟨h1, h2⟩
  · constructor
    · rintro (⟨h1, ⟨h3, h2⟩ | ⟨h3, _⟩⟩ | ⟨h1, h2⟩)
      · right; refine ⟨h, ?_⟩; have : c - (A.sum + X.sum) = 0 := by omega
        rw [this]; exact hR0
      · right; refine ⟨h, ?_⟩; have : c - (A.sum + X.sum) = 0 := by omega
        rw [this]; exact hR0
      · right; exact ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; refine ⟨by omega, Or.inl ⟨h1, h2⟩⟩
      · right; exact ⟨h1, h2⟩

theorem isCut_swap (A X Y R : List ℕ) (c : ℕ) (hs : X.sum = Y.sum)
    (h : c ≤ A.sum ∨ A.sum + X.sum ≤ c) :
    isCut c (A ++ X ++ R) ↔ isCut c (A ++ Y ++ R) := by
  rw [isCut_mid A X R c h, isCut_mid A Y R c (by rw [← hs]; exact h), hs]

theorem takeSum_append : ∀ (c : ℕ) (w : List ℕ), (takeSum c w).1 ++ (takeSum c w).2 = w
  | c, [] => by simp [takeSum]
  | c, x :: w => by
    by_cases h : c = 0
    · simp [takeSum, h]
    · simp [takeSum, h, takeSum_append (c - x) w]

theorem takeSum_sum : ∀ (c : ℕ) (w : List ℕ), isCut c w → (takeSum c w).1.sum = c
  | c, [], h => by simp [isCut] at h; simp [takeSum, h]
  | c, x :: w, h => by
    by_cases hc : c = 0
    · simp [takeSum, hc]
    · rcases h with h | ⟨h1, h2⟩
      · exact absurd h hc
      · simp [takeSum, hc, takeSum_sum (c - x) w h2]; omega

/-- **Lemma B** (formale). Rifare un blocco libero con una parola di somma 4 non cambia i blocchi liberi. -/
theorem lemmaB (k j : ℕ) (w f : List ℕ) (hj : j ∈ free k w) (hf : f.sum = 4) :
    free k (refill w j f) = free k w := by
  have hj' := hj
  simp only [free, List.mem_filter, decide_eq_true_eq, mem_cuts] at hj'
  obtain ⟨_, h0, h4⟩ := hj'
  set A := (takeSum (5 * j) w).1
  set rest := (takeSum (5 * j) w).2
  have hw : w = A ++ rest := (takeSum_append _ _).symm
  have hA : A.sum = 5 * j := takeSum_sum _ _ h0
  have h4' : isCut 4 rest := by
    rw [hw, isCut_append, hA] at h4
    rcases h4 with ⟨h, _⟩ | ⟨_, h⟩
    · omega
    · simpa using h
  set B := (takeSum 4 rest).1
  set R := (takeSum 4 rest).2
  have hr : rest = B ++ R := (takeSum_append _ _).symm
  have hB : B.sum = 4 := takeSum_sum _ _ h4'
  have hw2 : w = A ++ B ++ R := by rw [hw, hr, List.append_assoc]
  have hrf : refill w j f = A ++ f ++ R := rfl
  have key : ∀ c, (c ≤ 5 * j ∨ 5 * j + 4 ≤ c) → (c ∈ cuts (refill w j f) ↔ c ∈ cuts w) := by
    intro c hc
    rw [mem_cuts, mem_cuts, hrf, hw2]
    exact isCut_swap A f B R c (by rw [hf, hB]) (by rw [hA, hf]; omega)
  unfold free
  apply List.filter_congr
  intro i _
  simp only [decide_eq_decide]
  rw [key (5 * i) (by omega), key (5 * i + 4) (by omega)]

end Crank
