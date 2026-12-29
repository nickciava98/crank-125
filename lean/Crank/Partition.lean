import Crank.Cells
/-! Le celle partizionano `W_{5k+4}`, per `k ≥ 3`. -/
namespace Crank

theorem fill1111 : [1, 1, 1, 1] ∈ fills := by decide

theorem fusQ_eq (k : ℕ) (PL : List ℕ × ℕ) :
    fusQ k PL = PL.1 ++ [1, 1, 1, 1] ++ ([2, 2, 1] ++ rep [2, 1, 1, 1] (k - PL.2 - 1)) := by simp [fusQ]

/-- Le due metà di una cella fusa. -/
theorem struct_fused (k : ℕ) (hk : 3 ≤ k) (PL : List ℕ × ℕ) (hPL : PL ∈ fusT) :
    (∀ f ∈ fills, members k (PL.1 ++ f ++ rep [2, 1, 1, 1] (k - PL.2)) =
        fills.map (fun f => ([fidx f], PL.1 ++ f ++ rep [2, 1, 1, 1] (k - PL.2))) ∧
      base k (PL.1 ++ f ++ rep [2, 1, 1, 1] (k - PL.2)) = fusP k PL ∧
      PL.1 ++ f ++ rep [2, 1, 1, 1] (k - PL.2) ∈ wordsOf (5 * k + 4)) ∧
    (∀ f ∈ fills, members k (PL.1 ++ f ++ ([2, 2, 1] ++ rep [2, 1, 1, 1] (k - PL.2 - 1))) =
        fills.map (fun f => ([fidx f], PL.1 ++ f ++ ([2, 2, 1] ++ rep [2, 1, 1, 1] (k - PL.2 - 1)))) ∧
      base k (PL.1 ++ f ++ ([2, 2, 1] ++ rep [2, 1, 1, 1] (k - PL.2 - 1))) = fusQ k PL ∧
      PL.1 ++ f ++ ([2, 2, 1] ++ rep [2, 1, 1, 1] (k - PL.2 - 1)) ∈ wordsOf (5 * k + 4)) := by
  have hP := fusT_pre PL hPL
  have hL1 := fusT_le PL hPL
  have hQ1 := isSuf_Q1 (k - PL.2)
  have hQ2 := isSuf_Q2 (k - PL.2) (by omega)
  rw [show k - PL.2 - 1 = (k - PL.2) - 1 by omega]
  constructor
  · intro f hf
    exact struct_one k PL.2 PL.1 [1, 1, 1, 1] _ hP fill1111 hQ1 (by omega)
      (free_PfQ k PL.2 _ PL.1 _ _ hP fill1111 hQ1 (by omega)) f hf
  · intro f hf
    have := struct_one k PL.2 PL.1 [1, 1, 1, 1] _ hP fill1111 hQ2 (by omega)
      (free_PfQ k PL.2 _ PL.1 _ _ hP fill1111 hQ2 (by omega)) f hf
    rw [fusQ_eq, show k - PL.2 - 1 = (k - PL.2) - 1 by omega]
    exact this

/-- La cella di una parola il cui rappresentante è una parola delle fusioni contiene la parola. -/
theorem mem_fused (k : ℕ) (hk : 3 ≤ k) (PL : List ℕ × ℕ) (hPL : PL ∈ fusT) (x : List ℕ)
    (hx : x ∈ wordsOf (5 * k + 4)) (Q0 : List ℕ) (hQ0 : IsSuf (k - PL.2) Q0)
    (hb : base k x = PL.1 ++ [1, 1, 1, 1] ++ Q0) : ∃ f ∈ fills, x = PL.1 ++ f ++ Q0 := by
  obtain ⟨hw, hws⟩ := (mem_wordsOf _ x).mp hx
  have hP0 := fusT_pre PL hPL
  have hL1 := fusT_le PL hPL
  have hFb : ∀ j, j ∈ free k (PL.1 ++ [1, 1, 1, 1] ++ Q0) ↔ j = PL.2 :=
    free_PfQ k PL.2 _ PL.1 _ _ hP0 fill1111 hQ0 (by omega)
  rcases shape_of k x hw hws with ⟨L, P, f, Q, rfl, hP, hf, hQ, hLk, hG⟩ |
    ⟨L, R, P, f, M, g, Q, rfl, hP, hf, hg, hQ, hM, hMs, hLR, hRk, hG, hLm, hRm⟩
  · have hF := free_one k L P f [1, 1, 1, 1] Q hP hf fill1111 ((hG L).mpr rfl)
    have hG' : blocksG k (P ++ f ++ Q) = [L] := blocksG_single k L _ hG
    rw [base_one k L P f Q hP hf hG'] at hb
    have hLL : L = PL.2 := by
      have := (hFb L).mp (by rw [← hb, hF]; exact (hG L).mpr rfl); exact this
    obtain ⟨e1, e2⟩ := split_eq P ([1, 1, 1, 1] ++ Q) PL.1 ([1, 1, 1, 1] ++ Q0) (isPre_word L P hP)
      (isPre_word _ _ hP0) (by rw [isPre_sum L P hP, isPre_sum _ _ hP0, hLL]) (by simpa using hb)
    have e3 : Q = Q0 := List.append_cancel_left e2
    exact ⟨f, hf, by rw [e1, e3]⟩
  · exfalso
    have hF := free_two k L R P f [1, 1, 1, 1] M g [1, 1, 1, 1] Q hP hf fill1111 hg fill1111 hM hMs hLR
    rw [base_two k L R P f M g Q hP hf hg hM hMs hLR hG] at hb
    have h1 := (hFb L).mp (by rw [← hb, hF hLm hRm]; exact hLm)
    have h2 := (hFb R).mp (by rw [← hb, hF hLm hRm]; exact hRm)
    omega

/-- La cella fusa di una coppia. -/
def fused (k : ℕ) (p q : List ℕ) : List (List ℕ × List ℕ) :=
  (members k p).map (fun km => (0 :: km.1, km.2)) ++ (members k q).map (fun km => (1 :: km.1, km.2))

def prd (b : List ℕ) : List ℕ × List ℕ → Bool := fun pq => decide (pq.1 = b ∨ pq.2 = b)

theorem cell_none (k : ℕ) (w : List ℕ) (h : (fusions k).find? (prd (base k w)) = none) : cell k w = members k w := by
  simp only [cell]; unfold prd at h; rw [h]

theorem cell_some (k : ℕ) (w p q : List ℕ) (h : (fusions k).find? (prd (base k w)) = some (p, q)) :
    cell k w = fused k p q := by
  simp only [cell]; unfold prd at h; rw [h]; rfl

theorem Q1_ne_Q2 (m : ℕ) (hm : 2 ≤ m) : rep [2, 1, 1, 1] m ≠ [2, 2, 1] ++ rep [2, 1, 1, 1] (m - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [rep_succ]; simp

/-- **Le celle partizionano `W_{5k+4}`** (per `k ≥ 3`). -/
theorem cell_struct (k : ℕ) (hk : 3 ≤ k) (x : List ℕ) (hx : x ∈ wordsOf (5 * k + 4)) :
    x ∈ cw k x ∧ (cw k x).Nodup ∧ ∀ y ∈ cw k x, y ∈ wordsOf (5 * k + 4) ∧ cell k y = cell k x := by
  obtain ⟨hw, hws⟩ := (mem_wordsOf _ x).mp hx
  rcases heq : (fusions k).find? (prd (base k x)) with _ | ⟨p, q⟩
  · have hcx := cell_none k x heq
    have hcell : ∀ y, base k y = base k x → members k y = members k x → cell k y = cell k x := by
      intro y hb hm; rw [hcx, cell_none k y (by rw [hb]; exact heq), hm]
    rcases shape_of k x hw hws with ⟨L, P, f, Q, rfl, hP, hf, hQ, hLk, hG⟩ |
      ⟨L, R, P, f, M, g, Q, rfl, hP, hf, hg, hQ, hM, hMs, hLR, hRk, hG, hLm, hRm⟩
    · have S := struct_one k L P f Q hP hf hQ hLk hG
      have hcw : cw k (P ++ f ++ Q) = fills.map (fun f => P ++ f ++ Q) := by
        unfold cw; rw [hcx, (S f hf).1, List.map_map]; rfl
      rw [hcw]
      refine ⟨List.mem_map.mpr ⟨f, hf, rfl⟩, nodup_one P Q, ?_⟩
      intro y hy
      obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hy
      obtain ⟨m1, b1, w1⟩ := S f' hf'
      obtain ⟨m0, b0, _⟩ := S f hf
      exact ⟨w1, hcell _ (b1.trans b0.symm) (m1.trans m0.symm)⟩
    · have hmx := members_two_eq k L R P f M g Q hP hf hg hM hMs hLR hG
      have hcw : cw k (P ++ f ++ M ++ g ++ Q) = FG.map (fun fg => P ++ (fg.1 ++ M ++ fg.2) ++ Q) := by
        unfold cw; rw [hcx, hmx, cw_FG]
      rw [hcw]
      refine ⟨List.mem_map.mpr ⟨(f, g), by simp [FG, hf, hg], by simp⟩, nodup_two P M Q, ?_⟩
      intro y hy
      obtain ⟨⟨f', g'⟩, hfg, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hf', hg'⟩ := fg_mem hfg
      simp only at hf' hg' ⊢
      have hF := free_two k L R P f f' M g g' Q hP hf hf' hg hg' hM hMs hLR hLm hRm
      have hG' : blocksG k (P ++ f' ++ M ++ g' ++ Q) = [L, R] := by rw [blocksG_congr k _ _ hF, hG]
      have e : P ++ (f' ++ M ++ g') ++ Q = P ++ f' ++ M ++ g' ++ Q := by simp
      rw [e]
      refine ⟨word_of k _ ?_ ?_, hcell _ ?_ ?_⟩
      · simp only [isWord_append]
        exact ⟨⟨⟨⟨isPre_word L P hP, fill_word hf'⟩, hM⟩, fill_word hg'⟩, isSuf_word _ Q hQ⟩
      · have := hws; simp [fill_sum hf, fill_sum hg] at this
        simp [fill_sum hf', fill_sum hg']; omega
      · rw [base_two k L R P f' M g' Q hP hf' hg' hM hMs hLR hG', base_two k L R P f M g Q hP hf hg hM hMs hLR hG]
      · rw [members_two_eq k L R P f' M g' Q hP hf' hg' hM hMs hLR hG', hmx]
  · have hcx := cell_some k x p q heq
    have hmem := List.mem_of_find?_eq_some heq
    have hpr : prd (base k x) (p, q) = true := List.find?_some heq
    simp only [prd, decide_eq_true_eq] at hpr
    rw [fusions_eq k hk] at hmem
    obtain ⟨PL, hPL, hpq⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨rfl, rfl⟩ := hpq
    have S := struct_fused k hk PL hPL
    have hL1 := fusT_le PL hPL
    set Q1 := rep [2, 1, 1, 1] (k - PL.2)
    set Q2 := [2, 2, 1] ++ rep [2, 1, 1, 1] (k - PL.2 - 1)
    have hp : fusP k PL = PL.1 ++ [1, 1, 1, 1] ++ Q1 := rfl
    have hq : fusQ k PL = PL.1 ++ [1, 1, 1, 1] ++ Q2 := fusQ_eq k PL
    have hcw : cw k x = fills.map (fun f => PL.1 ++ f ++ Q1) ++ fills.map (fun f => PL.1 ++ f ++ Q2) := by
      unfold cw; rw [hcx, fused, hp, hq, (S.1 _ fill1111).1, (S.2 _ fill1111).1]
      simp [List.map_map, Function.comp_def]
    rw [hcw]
    refine ⟨?_, ?_, ?_⟩
    · rcases hpr with h | h
      · obtain ⟨f, hf, e⟩ := mem_fused k hk PL hPL x hx Q1 (isSuf_Q1 _) (by rw [← h, hp])
        exact List.mem_append_left _ (List.mem_map.mpr ⟨f, hf, e.symm⟩)
      · obtain ⟨f, hf, e⟩ := mem_fused k hk PL hPL x hx Q2
          (isSuf_Q2 _ (by omega)) (by rw [← h, hq])
        exact List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, e.symm⟩)
    · refine List.Nodup.append (nodup_one _ _) (nodup_one _ _) ?_
      intro y hy1 hy2
      obtain ⟨f1, hf1, rfl⟩ := List.mem_map.mp hy1
      obtain ⟨f2, hf2, e⟩ := List.mem_map.mp hy2
      simp only [List.append_assoc, List.append_cancel_left_eq] at e
      obtain ⟨_, e2⟩ := split_eq _ _ _ _ (fill_word hf2) (fill_word hf1) (by rw [fill_sum hf1, fill_sum hf2]) e
      exact Q1_ne_Q2 (k - PL.2) (by omega) (by first | exact e2 | exact e2.symm)
    · have hfind : ∀ y, (base k y = fusP k PL ∨ base k y = fusQ k PL) → cell k y = cell k x := by
        intro y hb
        rw [hcx]
        apply cell_some
        apply find_unique _ _ _ (by rw [fusions_eq k hk]; exact List.mem_map.mpr ⟨PL, hPL, rfl⟩)
        · simp only [prd, decide_eq_true_eq]; rcases hb with h | h; exact Or.inl h.symm; exact Or.inr h.symm
        · intro z hz hpz
          simp only [prd, decide_eq_true_eq] at hpz
          exact fusion_unique k hk z _ hz (by rw [fusions_eq k hk]; exact List.mem_map.mpr ⟨PL, hPL, rfl⟩)
            (base k y) hpz (by rcases hb with h | h; exact Or.inl h.symm; exact Or.inr h.symm)
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
        obtain ⟨_, b1, w1⟩ := S.1 f hf
        exact ⟨w1, hfind _ (Or.inl b1)⟩
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
        obtain ⟨_, b1, w1⟩ := S.2 f hf
        exact ⟨w1, hfind _ (Or.inr b1)⟩

end Crank
