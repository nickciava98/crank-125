import Crank.One
/-!
I blocchi di `G` in una parola scomposta, i membri della cella, le celle a un blocco e le celle fuse
(preprint §4.1 e §4.5, «Le fusioni»).
-/
namespace Crank

theorem blocksG_single (k L : ℕ) (w : List ℕ) (h : ∀ j, j ∈ free k w ↔ j = L) : blocksG k w = [L] := by
  have hL : L ∈ free k w := (h L).mpr rfl
  have hne : free k w ≠ [] := List.ne_nil_of_mem hL
  have h1 : (free k w).head? = some L := by
    rw [List.head?_eq_some_head hne, (h _).mp (List.head_mem hne)]
  have h2 : (free k w).getLast? = some L := by
    rw [List.getLast?_eq_some_getLast hne, (h _).mp (List.getLast_mem hne)]
  simp [blocksG, h1, h2]

theorem blocksG_two (k L R : ℕ) (w : List ℕ) (h1 : (free k w).head? = some L) (h2 : (free k w).getLast? = some R)
    (hLR : L ≠ R) : blocksG k w = [L, R] := by
  simp [blocksG, h1, h2, hLR]

/-- Il converso dei Lemmi P e Q: in `P f Q` l'unico blocco libero è `L`. -/
theorem free_PfQ (k L m : ℕ) (P f Q : List ℕ) (hP : IsPre L P) (hf : f ∈ fills) (hQ : IsSuf m Q) (hk : k = L + m) :
    ∀ j, j ∈ free k (P ++ f ++ Q) ↔ j = L := by
  have hPs := isPre_sum L P hP
  have hfs := fill_sum hf
  intro j
  rw [mem_free]
  constructor
  · rintro ⟨hj, h0, h4⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [List.append_assoc, isCut_pre _ _ _ (by omega)] at h4
      exact isPre_cut L P hP _ h4 (by omega)
    · rw [isCut_suf _ _ _ (by simp [hPs, hfs]; omega)] at h0
      exact isSuf_cut m Q hQ _ h0 (by simp [hPs, hfs]; omega)
  · intro hj; rw [hj]
    refine ⟨by omega, ?_, ?_⟩
    · rw [List.append_assoc, isCut_pre _ _ _ (by omega), ← hPs]; exact isCut_sum P
    · rw [isCut_pre _ _ _ (by simp [hPs, hfs]), show 5 * L + 4 = (P ++ f).sum by simp [hPs, hfs]]
      exact isCut_sum _

theorem members_one (k L : ℕ) (P f0 Q : List ℕ) (hP : IsPre L P) (hf0 : f0 ∈ fills)
    (hG : blocksG k (P ++ f0 ++ Q) = [L]) :
    members k (P ++ f0 ++ Q) = fills.map (fun f => ([fidx f], P ++ f ++ Q)) := by
  unfold members; rw [hG]
  apply List.map_congr_left
  intro f _
  rw [refill_eq P f0 Q f L (isPre_word L P hP) (fill_word hf0) (isPre_sum L P hP) (fill_sum hf0)]

theorem base_one (k L : ℕ) (P f0 Q : List ℕ) (hP : IsPre L P) (hf0 : f0 ∈ fills)
    (hG : blocksG k (P ++ f0 ++ Q) = [L]) : base k (P ++ f0 ++ Q) = P ++ [1, 1, 1, 1] ++ Q := by
  unfold base; rw [hG]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [refill_eq P f0 Q _ L (isPre_word L P hP) (fill_word hf0) (isPre_sum L P hP) (fill_sum hf0)]

theorem members_two (k L R : ℕ) (P f0 M g0 Q : List ℕ) (hP : IsPre L P) (hf0 : f0 ∈ fills) (hg0 : g0 ∈ fills)
    (hM : IsWord M) (hMs : M.sum = 5 * (R - L) - 4) (hLR : L < R)
    (hG : blocksG k (P ++ f0 ++ M ++ g0 ++ Q) = [L, R]) :
    (members k (P ++ f0 ++ M ++ g0 ++ Q)).map Prod.snd = FG.map (fun fg => P ++ (fg.1 ++ M ++ fg.2) ++ Q) ∧
      (members k (P ++ f0 ++ M ++ g0 ++ Q)).length = 25 := by
  unfold members; rw [hG]
  have hPw := isPre_word L P hP
  have hPs := isPre_sum L P hP
  have key : ∀ f g, f ∈ fills → g ∈ fills →
      refill (refill (P ++ f0 ++ M ++ g0 ++ Q) L f) R g = P ++ (f ++ M ++ g) ++ Q := by
    intro f g hf hg
    have e1 : P ++ f0 ++ M ++ g0 ++ Q = P ++ f0 ++ (M ++ g0 ++ Q) := by simp
    rw [e1, refill_eq P f0 _ f L hPw (fill_word hf0) hPs (fill_sum hf0)]
    have e2 : P ++ f ++ (M ++ g0 ++ Q) = (P ++ f ++ M) ++ g0 ++ Q := by simp
    rw [e2, refill_eq (P ++ f ++ M) g0 Q g R
      (isWord_append.mpr ⟨isWord_append.mpr ⟨hPw, fill_word hf⟩, hM⟩) (fill_word hg0)
      (by simp [hPs, fill_sum hf, hMs]; omega) (fill_sum hg0)]
    simp
  constructor
  · simp only [FG, List.map_flatMap, List.map_map]
    apply List.flatMap_congr
    intro f hf
    apply List.map_congr_left
    intro g hg
    simp only [Function.comp_apply, key f g hf hg]
  · simp [fills, wordsOf]

theorem valid_one (k L : ℕ) (hLk : L ≤ k) (P Q : List ℕ) (hP : IsPre L P) (hQ : IsSuf (k - L) Q)
    (C : List (List ℕ × List ℕ)) (hC : C.map Prod.snd = fills.map (fun f => P ++ f ++ Q)) (hlen : C.length = 5) :
    valid C = true ∨
      (((P = [] ∧ L = 0) ∨ (P = [1, 1, 1, 2] ∧ L = 1) ∨ (P = [1, 2, 2] ∧ L = 1)) ∧ Q = rep [2, 1, 1, 1] (k - L)) := by
  have hsum : ∀ X ∈ fills, (P ++ X ++ Q).sum % 5 = 4 := by
    intro X hX
    simp only [List.sum_append, isPre_sum L P hP, fill_sum hX, isSuf_sum _ Q hQ]; omega
  have h := valid_PXQ L (k - L) P Q hP hQ C fills hC (fun X hX => fill_word hX) hsum 1 hlen
    (msU.map (evR Fin.elim0)) 0
    (fun _ _ _ => by
      rw [msU, List.map_map]
      rw [show fills = fills.map id from (List.map_id _).symm, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff, List.map_id]
      apply List.forall₂_same.mpr
      intro f _
      simp [rU, evR, Function.comp_def])
  rcases h with h | ⟨hcP, hcQ, _, h⟩
  · exact Or.inl h
  · by_cases hb : ctxOf P Q ∈ badU
    · exact Or.inr (bad_shape L (k - L) P Q hP hQ hcP hcQ hb)
    · left; rw [h]
      exact certU _ (ctxOf_mem L (k - L) P Q hP hQ) hb

end Crank
