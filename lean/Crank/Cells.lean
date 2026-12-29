import Crank.Struct
/-!
Le celle partizionano `W_{5k+4}` (preprint §4.1, dopo il Lemma B): ogni parola sta nella sua cella, le parole di una
cella hanno tutte la stessa cella, e le parole di una cella sono distinte. Per `k ≥ 3`.
-/
namespace Crank

/-- Le parole della cella di `x`. -/
def cw (k : ℕ) (x : List ℕ) : List (List ℕ) := (cell k x).map Prod.snd

theorem split_eq (A B A' B' : List ℕ) (hA : IsWord A) (hA' : IsWord A') (hs : A.sum = A'.sum)
    (h : A ++ B = A' ++ B') : A = A' ∧ B = B' := by
  have e1 := takeSum_exact A B (isWord_pos hA)
  have e2 := takeSum_exact A' B' (isWord_pos hA')
  rw [h] at e1
  rw [← hs, e1] at e2
  simpa using e2

theorem fills_nodup : fills.Nodup := by decide
theorem FG_nodup : FG.Nodup := by decide

/-- Le sei parole delle fusioni sono distinte: lo dicono le prime dieci lettere. -/
def fusT : List (List ℕ × ℕ) := [([], 0), ([1, 1, 1, 2], 1), ([1, 2, 2], 1)]

def fusP (k : ℕ) (PL : List ℕ × ℕ) : List ℕ := PL.1 ++ [1, 1, 1, 1] ++ rep [2, 1, 1, 1] (k - PL.2)
def fusQ (k : ℕ) (PL : List ℕ × ℕ) : List ℕ := PL.1 ++ [1, 1, 1, 1] ++ [2, 2, 1] ++ rep [2, 1, 1, 1] (k - PL.2 - 1)

theorem fusions_eq (k : ℕ) (hk : 3 ≤ k) : fusions k = fusT.map (fun PL => (fusP k PL, fusQ k PL)) := by
  unfold fusions; rw [if_neg (by omega), if_pos (by omega)]; rfl

theorem rep_succ (x : List ℕ) (m : ℕ) : rep x (m + 1) = x ++ rep x m := by
  rw [rep_eq, rep_eq, List.replicate_succ, List.flatten_cons]

def tbl (PL : List ℕ × ℕ) : List ℕ × List ℕ :=
  if PL.2 = 0 then ([1, 1, 1, 1, 2, 1, 1, 1, 2, 1], [1, 1, 1, 1, 2, 2, 1, 2, 1, 1])
  else if PL.1.length = 4 then ([1, 1, 1, 2, 1, 1, 1, 1, 2, 1], [1, 1, 1, 2, 1, 1, 1, 1, 2, 2])
  else ([1, 2, 2, 1, 1, 1, 1, 2, 1, 1], [1, 2, 2, 1, 1, 1, 1, 2, 2, 1])

theorem take10 (k : ℕ) (hk : 3 ≤ k) (PL : List ℕ × ℕ) (hPL : PL ∈ fusT) :
    ((fusP k PL).take 10, (fusQ k PL).take 10) = tbl PL := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  simp only [fusT, List.mem_cons, List.mem_nil_iff, or_false] at hPL
  rcases hPL with rfl | rfl | rfl <;>
    simp [fusP, fusQ, tbl, show j + 3 - 0 = j + 2 + 1 by omega, show j + 3 - 1 = j + 1 + 1 by omega,
      show j + 3 - 1 - 1 = j + 1 by omega, rep_succ]

theorem tbl_inj : ∀ PL ∈ fusT, ∀ PL' ∈ fusT,
    ((tbl PL).1 = (tbl PL').1 ∨ (tbl PL).1 = (tbl PL').2 ∨ (tbl PL).2 = (tbl PL').1 ∨ (tbl PL).2 = (tbl PL').2) →
      PL = PL' := by decide

theorem fusion_unique (k : ℕ) (hk : 3 ≤ k) (pq pq' : List ℕ × List ℕ) (h : pq ∈ fusions k) (h' : pq' ∈ fusions k)
    (b : List ℕ) (hb : pq.1 = b ∨ pq.2 = b) (hb' : pq'.1 = b ∨ pq'.2 = b) : pq = pq' := by
  rw [fusions_eq k hk] at h h'
  obtain ⟨PL, hPL, rfl⟩ := List.mem_map.mp h
  obtain ⟨PL', hPL', rfl⟩ := List.mem_map.mp h'
  have t1 := take10 k hk PL hPL
  have t2 := take10 k hk PL' hPL'
  simp only [Prod.ext_iff] at t1 t2
  simp only at hb hb'
  have : PL = PL' := by
    apply tbl_inj PL hPL PL' hPL'
    rw [← t1.1, ← t1.2, ← t2.1, ← t2.2]
    rcases hb with hb | hb <;> rcases hb' with hb' | hb' <;> rw [hb, hb'] <;> simp
  rw [this]

theorem find_unique (l : List (List ℕ × List ℕ)) (pr : List ℕ × List ℕ → Bool) (pq : List ℕ × List ℕ)
    (hmem : pq ∈ l) (hp : pr pq = true) (huniq : ∀ z ∈ l, pr z = true → z = pq) : l.find? pr = some pq := by
  rcases h : l.find? pr with _ | z
  · exact absurd hp (by simpa using List.find?_eq_none.mp h pq hmem)
  · rw [huniq z (List.mem_of_find?_eq_some h) (List.find?_some h)]

theorem members_two_eq (k L R : ℕ) (P f0 M g0 Q : List ℕ) (hP : IsPre L P) (hf0 : f0 ∈ fills) (hg0 : g0 ∈ fills)
    (hM : IsWord M) (hMs : M.sum = 5 * (R - L) - 4) (hLR : L < R)
    (hG : blocksG k (P ++ f0 ++ M ++ g0 ++ Q) = [L, R]) :
    members k (P ++ f0 ++ M ++ g0 ++ Q) =
      fills.flatMap (fun f => fills.map (fun g => ([fidx f, fidx g], P ++ (f ++ M ++ g) ++ Q))) := by
  unfold members; rw [hG]
  have hPw := isPre_word L P hP
  have hPs := isPre_sum L P hP
  apply List.flatMap_congr
  intro f hf
  apply List.map_congr_left
  intro g hg
  have e1 : P ++ f0 ++ M ++ g0 ++ Q = P ++ f0 ++ (M ++ g0 ++ Q) := by simp
  rw [e1, refill_eq P f0 _ f L hPw (fill_word hf0) hPs (fill_sum hf0)]
  have e2 : P ++ f ++ (M ++ g0 ++ Q) = (P ++ f ++ M) ++ g0 ++ Q := by simp
  rw [e2, refill_eq (P ++ f ++ M) g0 Q g R
    (isWord_append.mpr ⟨isWord_append.mpr ⟨hPw, fill_word hf⟩, hM⟩) (fill_word hg0)
    (by simp [hPs, fill_sum hf, hMs]; omega) (fill_sum hg0)]
  simp

theorem word_of (k : ℕ) (y : List ℕ) (hw : IsWord y) (hs : y.sum = 5 * k + 4) : y ∈ wordsOf (5 * k + 4) :=
  (mem_wordsOf _ y).mpr ⟨hw, hs⟩

theorem fusT_pre : ∀ PL ∈ fusT, IsPre PL.2 PL.1 := by
  intro PL h
  simp only [fusT, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact isPre_nil
  · exact isPre_1112
  · exact isPre_122

theorem fusT_le : ∀ PL ∈ fusT, PL.2 ≤ 1 := by decide

/-- Le celle a un blocco. -/
theorem struct_one (k L : ℕ) (P f0 Q : List ℕ) (hP : IsPre L P) (hf0 : f0 ∈ fills) (hQ : IsSuf (k - L) Q)
    (hLk : L ≤ k) (hG : ∀ j, j ∈ free k (P ++ f0 ++ Q) ↔ j = L) :
    ∀ f ∈ fills, members k (P ++ f ++ Q) = fills.map (fun f => ([fidx f], P ++ f ++ Q)) ∧
      base k (P ++ f ++ Q) = P ++ [1, 1, 1, 1] ++ Q ∧ P ++ f ++ Q ∈ wordsOf (5 * k + 4) := by
  intro f hf
  have hF : free k (P ++ f ++ Q) = free k (P ++ f0 ++ Q) := free_one k L P f0 f Q hP hf0 hf ((hG L).mpr rfl)
  have hG' : blocksG k (P ++ f ++ Q) = [L] := by
    rw [blocksG_congr k _ _ hF]; exact blocksG_single k L _ hG
  refine ⟨members_one k L P f Q hP hf hG', base_one k L P f Q hP hf hG', word_of k _ ?_ ?_⟩
  · exact isWord_append.mpr ⟨isWord_append.mpr ⟨isPre_word L P hP, fill_word hf⟩, isSuf_word _ Q hQ⟩
  · simp [isPre_sum L P hP, fill_sum hf, isSuf_sum _ Q hQ]; omega

theorem nodup_one (P Q : List ℕ) : (fills.map (fun f => P ++ f ++ Q)).Nodup := by
  apply fills_nodup.map
  intro f f' h
  simp only [List.append_assoc, List.append_cancel_left_eq] at h
  exact List.append_cancel_right h

theorem nodup_two (P M Q : List ℕ) : (FG.map (fun fg => P ++ (fg.1 ++ M ++ fg.2) ++ Q)).Nodup := by
  apply FG_nodup.map_on
  intro fg hfg fg' hfg' h
  obtain ⟨h1, h2⟩ := fg_mem hfg
  obtain ⟨h1', h2'⟩ := fg_mem hfg'
  simp only [List.append_assoc, List.append_cancel_left_eq] at h
  obtain ⟨e1, h⟩ := split_eq _ _ _ _ (fill_word h1) (fill_word h1') (by rw [fill_sum h1, fill_sum h1']) h
  simp only [List.append_cancel_left_eq] at h
  obtain ⟨e2, _⟩ := split_eq _ _ _ _ (fill_word h2) (fill_word h2') (by rw [fill_sum h2, fill_sum h2']) h
  exact Prod.ext e1 e2

theorem cw_FG (P M Q : List ℕ) :
    (fills.flatMap (fun f => fills.map (fun g => ([fidx f, fidx g], P ++ (f ++ M ++ g) ++ Q)))).map Prod.snd =
      FG.map (fun fg => P ++ (fg.1 ++ M ++ fg.2) ++ Q) := by
  simp only [FG, List.map_flatMap, List.map_map]; rfl

end Crank
