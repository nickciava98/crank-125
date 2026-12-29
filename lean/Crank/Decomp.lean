import Crank.Cctx
/-!
Scomposizione di una parola intorno ai blocchi di `G = {L, R}` (preprint §4.2): `w = P f Q` o `w = P f M g Q`, con
`P` prefisso del Lemma P e `Q` suffisso del Lemma Q, e i membri della cella scritti come `P X Q`.
-/
namespace Crank

theorem refill_eq (A X B Y : List ℕ) (j : ℕ) (hA : IsWord A) (hX : IsWord X) (hs : A.sum = 5 * j)
    (hx : X.sum = 4) : refill (A ++ X ++ B) j Y = A ++ Y ++ B := by
  unfold refill
  have h1 : takeSum (5 * j) (A ++ X ++ B) = (A, X ++ B) := by
    rw [List.append_assoc, ← hs]; exact takeSum_exact A _ (isWord_pos hA)
  have h2 : takeSum 4 (X ++ B) = (X, B) := by rw [← hx]; exact takeSum_exact X _ (isWord_pos hX)
  simp only [h1, h2]

theorem isCut_pre (A B : List ℕ) (c : ℕ) (hc : c ≤ A.sum) : isCut c (A ++ B) ↔ isCut c A := by
  rw [isCut_append]
  constructor
  · rintro (⟨_, h⟩ | ⟨h1, _⟩)
    · exact h
    · have : c = A.sum := by omega
      rw [this]; exact isCut_sum A
  · intro h; exact Or.inl ⟨hc, h⟩

theorem isCut_suf (A B : List ℕ) (c : ℕ) (hc : A.sum ≤ c) : isCut c (A ++ B) ↔ isCut (c - A.sum) B := by
  rw [isCut_append]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h⟩)
    · have : c - A.sum = 0 := by omega
      rw [this]; exact isCut_zero B
    · exact h
  · intro h; exact Or.inr ⟨hc, h⟩

theorem mem_free (k : ℕ) (w : List ℕ) (j : ℕ) :
    j ∈ free k w ↔ j ≤ k ∧ isCut (5 * j) w ∧ isCut (5 * j + 4) w := by
  simp only [free, List.mem_filter, List.mem_range, decide_eq_true_eq, mem_cuts]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by omega, b, c⟩

theorem free_pairwise (k : ℕ) (w : List ℕ) : (free k w).Pairwise (· < ·) :=
  List.Pairwise.filter _ (List.pairwise_lt_range)

theorem head_le (l : List ℕ) (hl : l.Pairwise (· < ·)) (a : ℕ) (ha : l.head? = some a) :
    ∀ j ∈ l, a ≤ j := by
  rcases l with _ | ⟨b, l⟩
  · simp at ha
  · simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact le_rfl
    · exact le_of_lt (List.rel_of_pairwise_cons hl hj)

theorem le_last (l : List ℕ) (hl : l.Pairwise (· < ·)) (a : ℕ) (ha : l.getLast? = some a) :
    ∀ j ∈ l, j ≤ a := by
  have h2 : l.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hl
  have h3 : l.reverse.head? = some a := by rw [List.head?_reverse]; exact ha
  rcases hr : l.reverse with _ | ⟨b, r⟩
  · rw [hr] at h3; simp at h3
  · rw [hr] at h2 h3
    simp only [List.head?_cons, Option.some.injEq] at h3
    subst h3
    intro j hj
    have : j ∈ b :: r := by rw [← hr]; simpa using hj
    rcases List.mem_cons.mp this with rfl | hj'
    · exact le_rfl
    · exact le_of_lt (List.rel_of_pairwise_cons h2 hj')

theorem fill_mem (f : List ℕ) : f ∈ fills ↔ IsWord f ∧ f.sum = 4 := mem_wordsOf 4 f

/-- Il prefisso prima del primo blocco libero è del Lemma P. -/
theorem pre_of (k L : ℕ) (w P B : List ℕ) (hw : IsWord w) (he : w = P ++ B) (hs : P.sum = 5 * L)
    (hL : ∀ j ∈ free k w, L ≤ j) (hLk : L ≤ k) : IsPre L P := by
  have hP : IsWord P := (isWord_append.mp (he ▸ hw)).1
  apply lemmaP L P hP hs
  intro j hj ⟨h1, h2⟩
  have := hL j ((mem_free k w j).mpr ⟨by omega, by rw [he, isCut_pre _ _ _ (by omega)]; exact h1,
    by rw [he, isCut_pre _ _ _ (by omega)]; exact h2⟩)
  omega

/-- Il suffisso dopo l'ultimo blocco libero è del Lemma Q. -/
theorem suf_of (k R : ℕ) (w A Q : List ℕ) (hw : IsWord w) (he : w = A ++ Q) (hs : A.sum = 5 * R + 4)
    (hws : w.sum = 5 * k + 4) (hR : ∀ j ∈ free k w, j ≤ R) (hRk : R ≤ k) : IsSuf (k - R) Q := by
  have hQ : IsWord Q := (isWord_append.mp (he ▸ hw)).2
  have hQs : Q.sum = 5 * (k - R) := by rw [he, List.sum_append] at hws; omega
  apply lemmaQ (k - R) Q hQ hQs
  intro i hi1 hi2 ⟨h1, h2⟩
  have := hR (R + i) ((mem_free k w _).mpr ⟨by omega,
    by rw [he, isCut_suf _ _ _ (by omega)]; rw [show 5 * (R + i) - A.sum = 5 * i - 4 by omega]; exact h1,
    by rw [he, isCut_suf _ _ _ (by omega)]; rw [show 5 * (R + i) + 4 - A.sum = 5 * i by omega]; exact h2⟩)
  omega

/-- Scomposizione a un blocco. -/
theorem decomp1 (k L : ℕ) (w : List ℕ) (hw : IsWord w) (hws : w.sum = 5 * k + 4) (hLf : L ∈ free k w)
    (hall : ∀ j ∈ free k w, j = L) :
    ∃ P f Q, w = P ++ f ++ Q ∧ IsPre L P ∧ f ∈ fills ∧ IsSuf (k - L) Q := by
  obtain ⟨hLk, h0, h4⟩ := (mem_free k w L).mp hLf
  obtain ⟨P, rest, e1, hP, _⟩ := split_at_cut w (5 * L) h0
  have h4' : isCut 4 rest := by rw [e1, isCut_suf _ _ _ (by omega), hP] at h4; simpa using h4
  obtain ⟨f, Q, e2, hf, _⟩ := split_at_cut rest 4 h4'
  have hwe : w = P ++ f ++ Q := by rw [e1, e2, List.append_assoc]
  have hfw : IsWord f := (isWord_append.mp (isWord_append.mp (hwe ▸ hw)).1).2
  refine ⟨P, f, Q, hwe, pre_of k L w P (f ++ Q) hw (by rw [hwe, List.append_assoc]) hP
    (fun j hj => (hall j hj).ge) hLk, (fill_mem f).mpr ⟨hfw, hf⟩, ?_⟩
  exact suf_of k L w (P ++ f) Q hw hwe (by simp [hP, hf]) hws (fun j hj => (hall j hj).le) hLk

/-- Scomposizione a due blocchi. -/
theorem decomp2 (k L R : ℕ) (w : List ℕ) (hw : IsWord w) (hws : w.sum = 5 * k + 4) (hLf : L ∈ free k w)
    (hRf : R ∈ free k w) (hLR : L < R) (hL : ∀ j ∈ free k w, L ≤ j) (hR : ∀ j ∈ free k w, j ≤ R) :
    ∃ P f M g Q, w = P ++ f ++ M ++ g ++ Q ∧ IsPre L P ∧ f ∈ fills ∧ g ∈ fills ∧ IsSuf (k - R) Q ∧
      IsWord M ∧ M.sum = 5 * (R - L) - 4 := by
  obtain ⟨hLk, h0, h4⟩ := (mem_free k w L).mp hLf
  obtain ⟨hRk, h0R, h4R⟩ := (mem_free k w R).mp hRf
  obtain ⟨P, r1, e1, hP, _⟩ := split_at_cut w (5 * L) h0
  have c1 : ∀ c, 5 * L ≤ c → (isCut c w ↔ isCut (c - 5 * L) r1) := by
    intro c hc; rw [e1, isCut_suf _ _ _ (by omega), hP]
  have h4' : isCut 4 r1 := by have := (c1 _ (by omega)).mp h4; simpa using this
  obtain ⟨f, r2, e2, hf, _⟩ := split_at_cut r1 4 h4'
  have c2 : ∀ c, 5 * L + 4 ≤ c → (isCut c w ↔ isCut (c - (5 * L + 4)) r2) := by
    intro c hc; rw [c1 c (by omega), e2, isCut_suf _ _ _ (by omega), hf]
    rw [show c - 5 * L - 4 = c - (5 * L + 4) by omega]
  have h0R' : isCut (5 * R - (5 * L + 4)) r2 := (c2 _ (by omega)).mp h0R
  obtain ⟨M, r3, e3, hM, _⟩ := split_at_cut r2 _ h0R'
  have c3 : ∀ c, 5 * R ≤ c → (isCut c w ↔ isCut (c - 5 * R) r3) := by
    intro c hc; rw [c2 c (by omega), e3, isCut_suf _ _ _ (by omega), hM]
    rw [show c - (5 * L + 4) - (5 * R - (5 * L + 4)) = c - 5 * R by omega]
  have h4R' : isCut 4 r3 := by have := (c3 _ (by omega)).mp h4R; simpa using this
  obtain ⟨g, Q, e4, hg, _⟩ := split_at_cut r3 4 h4R'
  have hwe : w = P ++ f ++ M ++ g ++ Q := by rw [e1, e2, e3, e4]; simp
  have hw' := hwe ▸ hw
  simp only [isWord_append] at hw'
  refine ⟨P, f, M, g, Q, hwe, pre_of k L w P (f ++ M ++ g ++ Q) hw (by rw [hwe]; simp) hP hL hLk,
    (fill_mem f).mpr ⟨hw'.1.1.1.2, hf⟩, (fill_mem g).mpr ⟨hw'.1.2, hg⟩, ?_, hw'.1.1.2, by omega⟩
  exact suf_of k R w (P ++ f ++ M ++ g) Q hw hwe (by simp [hP, hf, hM, hg]; omega) hws hR hRk

end Crank
