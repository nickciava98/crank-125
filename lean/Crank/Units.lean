import Crank.LemmaL
/-!
Corse e tagli dei prefissi e dei suffissi dei Lemmi P e Q (preprint §4.2, Lemma C): le corse di un prefisso sono i
blocchi `[3]`, `[1, 0]`, `[0, 1]` dei suoi pezzi, quelle di un suffisso i blocchi `[3]`, `[0, 1]`, `[1, 0]`.
-/
namespace Crank

/-- I pezzi di un suffisso: i rovesci dei pezzi di un prefisso. -/
def runits : List (List ℕ) := [[2, 1, 1, 1], [2, 2, 1], [2, 1, 2]]

/-- Il blocco di corse di un pezzo di prefisso. -/
def blkP (u : List ℕ) : List ℕ := (runs u).dropLast

/-- Il blocco di corse di un pezzo di suffisso. -/
def blkQ (u : List ℕ) : List ℕ := (runs u).tail

theorem runs_unit_append (u P : List ℕ) (hu : u ∈ units) : runs (u ++ P) = blkP u ++ runs P := by
  rw [runs_append]
  obtain ⟨h, t, e⟩ := runs_cons_eq P
  rw [e, glue_eq _ (runs_ne_nil u)]
  simp only [units, List.mem_cons, List.mem_nil_iff, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> simp [blkP, runs]

theorem runs_pre (l : List (List ℕ)) (hl : ∀ u ∈ l, u ∈ units) :
    runs l.flatten = l.flatMap blkP ++ [0] := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.flatten_cons, runs_unit_append u _ (hl u (by simp)), ih (fun v hv => hl v (by simp [hv]))]
    simp

theorem runs_runit_append (u Q : List ℕ) (hu : u ∈ runits) (hQ : runs Q = 0 :: (runs Q).tail) :
    runs (u ++ Q) = 0 :: (blkQ u ++ (runs Q).tail) := by
  rw [runs_append, hQ]
  simp only [runits, List.mem_cons, List.mem_nil_iff, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> rfl

theorem runs_suf (l : List (List ℕ)) (hl : ∀ u ∈ l, u ∈ runits) :
    runs l.flatten = 0 :: l.flatMap blkQ := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have ih' := ih (fun v hv => hl v (by simp [hv]))
    rw [List.flatten_cons, runs_runit_append u _ (hl u (by simp)) (by rw [ih']; rfl), ih']
    simp

theorem units_reverse : ∀ u ∈ units, u.reverse ∈ runits := by simp [units, runits]

/-- Un suffisso è una concatenazione di pezzi rovesciati. -/
theorem isSuf_flatten (m : ℕ) (Q : List ℕ) (h : IsSuf m Q) :
    ∃ l : List (List ℕ), l.length = m ∧ (∀ u ∈ l, u ∈ runits) ∧ Q = l.flatten := by
  obtain ⟨l, hl, hu, he⟩ := h
  refine ⟨(l.map List.reverse).reverse, by simp [hl], ?_, ?_⟩
  · intro v hv
    simp only [List.mem_reverse, List.mem_map] at hv
    obtain ⟨u, hu', rfl⟩ := hv
    exact units_reverse u (hu u hu')
  · rw [← List.reverse_reverse Q, he, List.reverse_flatten]

/-! ### Tagli -/

theorem isCut_unit (u : List ℕ) (hu : u ∈ units) (c : ℕ) (hc : isCut c u) : c % 5 ≠ 4 := by
  have hle := isCut_le u c hc
  simp only [units, List.mem_cons, List.mem_nil_iff, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> simp at hle <;> interval_cases c <;> simp_all [isCut]

theorem isCut_runit (u : List ℕ) (hu : u ∈ runits) (c : ℕ) (hc : isCut c u) : c % 5 ≠ 1 := by
  have hle := isCut_le u c hc
  simp only [runits, List.mem_cons, List.mem_nil_iff, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> simp at hle <;> interval_cases c <;> simp_all [isCut]

theorem sum_flatten5 (l : List (List ℕ)) (hs : ∀ u ∈ l, u.sum = 5) : l.flatten.sum = 5 * l.length := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [List.flatten_cons, List.sum_append, List.length_cons]
    rw [hs u (by simp), ih (fun v hv => hs v (by simp [hv]))]; ring

theorem isCut_flatten (S : List (List ℕ)) (r : ℕ) (hS : ∀ u ∈ S, u.sum = 5)
    (hcut : ∀ u ∈ S, ∀ c, isCut c u → c % 5 ≠ r) (hr : r ≠ 0) :
    ∀ l : List (List ℕ), (∀ u ∈ l, u ∈ S) → ∀ c, isCut c l.flatten → c % 5 ≠ r
  | [], _, c, h => by simp [isCut] at h; omega
  | u :: l, hl, c, h => by
    rw [List.flatten_cons, isCut_append] at h
    have hu5 := hS u (hl u (by simp))
    rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact hcut u (hl u (by simp)) c h
    · have := isCut_flatten S r hS hcut hr l (fun v hv => hl v (by simp [hv])) _ h2
      omega

theorem runit_sum : ∀ u ∈ runits, u.sum = 5 := by simp [runits]

theorem isPre_cut (L : ℕ) (P : List ℕ) (h : IsPre L P) (c : ℕ) (hc : isCut c P) : c % 5 ≠ 4 := by
  obtain ⟨l, _, hu, rfl⟩ := h
  exact isCut_flatten units 4 unit_sum isCut_unit (by norm_num) l hu c hc

theorem isSuf_cut (m : ℕ) (Q : List ℕ) (h : IsSuf m Q) (c : ℕ) (hc : isCut c Q) : c % 5 ≠ 1 := by
  obtain ⟨l, _, hu, rfl⟩ := isSuf_flatten m Q h
  exact isCut_flatten runits 1 runit_sum isCut_runit (by norm_num) l hu c hc

theorem isPre_sum (L : ℕ) (P : List ℕ) (h : IsPre L P) : P.sum = 5 * L := by
  obtain ⟨l, hl, hu, rfl⟩ := h
  rw [sum_flatten5 l (fun u hu' => unit_sum u (hu u hu')), hl]

theorem isSuf_sum (m : ℕ) (Q : List ℕ) (h : IsSuf m Q) : Q.sum = 5 * m := by
  obtain ⟨l, hl, hu, rfl⟩ := isSuf_flatten m Q h
  rw [sum_flatten5 l (fun u hu' => runit_sum u (hu u hu')), hl]

theorem isPre_word (L : ℕ) (P : List ℕ) (h : IsPre L P) : IsWord P := by
  obtain ⟨l, _, hu, rfl⟩ := h
  intro x hx
  obtain ⟨u, hu', hx'⟩ := List.mem_flatten.mp hx
  exact unit_word u (hu u hu') x hx'

theorem isSuf_word (m : ℕ) (Q : List ℕ) (h : IsSuf m Q) : IsWord Q :=
  isWord_reverse.mp (isPre_word m _ h)

end Crank
