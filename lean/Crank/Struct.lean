import Crank.Valid
/-!
Struttura delle celle per la parte 2 del Teorema CC: `F(w) ≠ ∅` (preprint §4.1), forma di una parola rispetto ai
blocchi di `G`, e membri e rappresentante invarianti dentro la cella (Lemma B).
-/
namespace Crank

theorem cut_or_succ : ∀ (w : List ℕ), IsWord w → ∀ c, c < w.sum → isCut c w ∨ isCut (c + 1) w
  | [], _, c, h => by simp at h
  | x :: w, hw, c, h => by
    obtain ⟨hx, hw'⟩ := isWord_cons.mp hw
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · exact Or.inl (Or.inl rfl)
    rcases hx with rfl | rfl
    · rcases cut_or_succ w hw' (c - 1) (by simp at h; omega) with h1 | h1
      · exact Or.inl (Or.inr ⟨by omega, h1⟩)
      · exact Or.inr (Or.inr ⟨by omega, by rw [show c + 1 - 1 = c - 1 + 1 by omega]; exact h1⟩)
    · by_cases hc1 : c = 1
      · subst hc1; exact Or.inr (Or.inr ⟨le_rfl, isCut_zero w⟩)
      · rcases cut_or_succ w hw' (c - 2) (by simp at h; omega) with h1 | h1
        · exact Or.inl (Or.inr ⟨by omega, h1⟩)
        · exact Or.inr (Or.inr ⟨by omega, by rw [show c + 1 - 2 = c - 2 + 1 by omega]; exact h1⟩)

/-- `F(w) ≠ ∅` (preprint §4.1). -/
theorem free_ne_nil (k : ℕ) (w : List ℕ) (hw : IsWord w) (hs : w.sum = 5 * k + 4) : free k w ≠ [] := by
  classical
  have hex : ∃ j, isCut (5 * j + 4) w := ⟨k, by rw [← hs]; exact isCut_sum w⟩
  set j0 := Nat.find hex with hj0
  have hcut : isCut (5 * j0 + 4) w := Nat.find_spec hex
  have hj0k : j0 ≤ k := Nat.find_min' hex (by rw [← hs]; exact isCut_sum w)
  rcases Nat.eq_zero_or_pos j0 with h0 | hpos
  · exact List.ne_nil_of_mem ((mem_free k w 0).mpr ⟨by omega, isCut_zero w, by rw [h0] at hcut; simpa using hcut⟩)
  · have hmin : ¬ isCut (5 * (j0 - 1) + 4) w := Nat.find_min hex (by omega)
    rcases cut_or_succ w hw (5 * (j0 - 1) + 4) (by omega) with h | h
    · exact absurd h hmin
    · exact List.ne_nil_of_mem ((mem_free k w j0).mpr ⟨hj0k, by rw [show 5 * j0 = 5 * (j0 - 1) + 4 + 1 by omega]; exact h,
        hcut⟩)

theorem blocksG_congr (k : ℕ) (w v : List ℕ) (h : free k v = free k w) : blocksG k v = blocksG k w := by
  unfold blocksG; rw [h]

/-- Le due forme di una parola. -/
inductive Shape (k : ℕ) (x : List ℕ) : Prop
  | one (L : ℕ) (P f Q : List ℕ) (hx : x = P ++ f ++ Q) (hP : IsPre L P) (hf : f ∈ fills)
      (hQ : IsSuf (k - L) Q) (hLk : L ≤ k) (hG : ∀ j, j ∈ free k x ↔ j = L)
  | two (L R : ℕ) (P f M g Q : List ℕ) (hx : x = P ++ f ++ M ++ g ++ Q) (hP : IsPre L P) (hf : f ∈ fills)
      (hg : g ∈ fills) (hQ : IsSuf (k - R) Q) (hM : IsWord M) (hMs : M.sum = 5 * (R - L) - 4) (hLR : L < R)
      (hRk : R ≤ k) (hG : blocksG k x = [L, R]) (hLm : L ∈ free k x) (hRm : R ∈ free k x)

theorem shape_of (k : ℕ) (x : List ℕ) (hw : IsWord x) (hws : x.sum = 5 * k + 4) : Shape k x := by
  have hne := free_ne_nil k x hw hws
  set L := (free k x).head hne
  set R := (free k x).getLast hne
  have hLm : L ∈ free k x := List.head_mem hne
  have hRm : R ∈ free k x := List.getLast_mem hne
  have hLh : (free k x).head? = some L := List.head?_eq_some_head hne
  have hRh : (free k x).getLast? = some R := List.getLast?_eq_some_getLast hne
  have hL : ∀ j ∈ free k x, L ≤ j := head_le _ (free_pairwise k x) L hLh
  have hR : ∀ j ∈ free k x, j ≤ R := le_last _ (free_pairwise k x) R hRh
  have hLk := ((mem_free k x L).mp hLm).1
  by_cases hLR : L = R
  · have hall : ∀ j ∈ free k x, j = L := fun j hj => le_antisymm (hLR ▸ hR j hj) (hL j hj)
    obtain ⟨P, f, Q, hx, hP, hf, hQ⟩ := decomp1 k L x hw hws hLm hall
    exact Shape.one L P f Q hx hP hf hQ hLk (fun j => ⟨hall j, fun h => h ▸ hLm⟩)
  · have hlt : L < R := lt_of_le_of_ne (hL R hRm) hLR
    obtain ⟨P, f, M, g, Q, hx, hP, hf, hg, hQ, hM, hMs⟩ := decomp2 k L R x hw hws hLm hRm hlt hL hR
    exact Shape.two L R P f M g Q hx hP hf hg hQ hM hMs hlt ((mem_free _ _ R).mp hRm).1
      (blocksG_two k L R x hLh hRh hLR) hLm hRm

/-- Le parole di una cella a un blocco hanno gli stessi blocchi liberi. -/
theorem free_one (k L : ℕ) (P f f' Q : List ℕ) (hP : IsPre L P) (hf : f ∈ fills) (hf' : f' ∈ fills)
    (hLf : L ∈ free k (P ++ f ++ Q)) : free k (P ++ f' ++ Q) = free k (P ++ f ++ Q) := by
  rw [← refill_eq P f Q f' L (isPre_word L P hP) (fill_word hf) (isPre_sum L P hP) (fill_sum hf)]
  exact lemmaB k L _ f' hLf (fill_sum hf')

theorem free_two (k L R : ℕ) (P f f' M g g' Q : List ℕ) (hP : IsPre L P) (hf : f ∈ fills) (hf' : f' ∈ fills)
    (hg : g ∈ fills) (hg' : g' ∈ fills) (hM : IsWord M) (hMs : M.sum = 5 * (R - L) - 4) (hLR : L < R)
    (hLf : L ∈ free k (P ++ f ++ M ++ g ++ Q)) (hRf : R ∈ free k (P ++ f ++ M ++ g ++ Q)) :
    free k (P ++ f' ++ M ++ g' ++ Q) = free k (P ++ f ++ M ++ g ++ Q) := by
  have hPw := isPre_word L P hP
  have hPs := isPre_sum L P hP
  have e1 : P ++ f ++ M ++ g ++ Q = P ++ f ++ (M ++ g ++ Q) := by simp
  have r1 : refill (P ++ f ++ M ++ g ++ Q) L f' = P ++ f' ++ M ++ g ++ Q := by
    rw [e1, refill_eq P f _ f' L hPw (fill_word hf) hPs (fill_sum hf)]; simp
  have hF1 : free k (P ++ f' ++ M ++ g ++ Q) = free k (P ++ f ++ M ++ g ++ Q) := by
    rw [← r1]; exact lemmaB k L _ f' hLf (fill_sum hf')
  have e2 : P ++ f' ++ M ++ g ++ Q = (P ++ f' ++ M) ++ g ++ Q := by simp
  have r2 : refill (P ++ f' ++ M ++ g ++ Q) R g' = P ++ f' ++ M ++ g' ++ Q := by
    rw [e2, refill_eq (P ++ f' ++ M) g Q g' R
      (isWord_append.mpr ⟨isWord_append.mpr ⟨hPw, fill_word hf'⟩, hM⟩) (fill_word hg)
      (by simp [hPs, fill_sum hf', hMs]; omega) (fill_sum hg)]
  rw [← r2, lemmaB k R _ g' (by rw [hF1]; exact hRf) (fill_sum hg'), hF1]

theorem base_two (k L R : ℕ) (P f M g Q : List ℕ) (hP : IsPre L P) (hf : f ∈ fills) (hg : g ∈ fills)
    (hM : IsWord M) (hMs : M.sum = 5 * (R - L) - 4) (hLR : L < R) (hG : blocksG k (P ++ f ++ M ++ g ++ Q) = [L, R]) :
    base k (P ++ f ++ M ++ g ++ Q) = P ++ [1, 1, 1, 1] ++ M ++ [1, 1, 1, 1] ++ Q := by
  unfold base; rw [hG]
  simp only [List.foldl_cons, List.foldl_nil]
  have hPw := isPre_word L P hP
  have hPs := isPre_sum L P hP
  have e1 : P ++ f ++ M ++ g ++ Q = P ++ f ++ (M ++ g ++ Q) := by simp
  rw [e1, refill_eq P f _ _ L hPw (fill_word hf) hPs (fill_sum hf)]
  have e2 : P ++ [1, 1, 1, 1] ++ (M ++ g ++ Q) = (P ++ [1, 1, 1, 1] ++ M) ++ g ++ Q := by simp
  rw [e2, refill_eq (P ++ [1, 1, 1, 1] ++ M) g Q _ R
    (isWord_append.mpr ⟨isWord_append.mpr ⟨hPw, by simp [IsWord]⟩, hM⟩) (fill_word hg)
    (by simp [hPs, hMs]; omega) (fill_sum hg)]

end Crank
