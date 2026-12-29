import Crank.CA.Part
import Crank.LemmaL
/-!
Dati delle due forme (ramo C §11, Lemma L′): una cella a un blocco è `Pre · zona · tl` con la zona
`g_L 2 f 2 h₁ 2 h₂` (i pezzi che esistono); una cella a due blocchi è `P · f M g · Q`. Contesti: `Pre`, `P` vuoti o
finiti con un 2, `tl`, `Q` vuoti o iniziati con un 2, corse al più `z − 2`.
-/
namespace Crank.CA
open Crank

theorem units_word_sum (z : ℕ) (hz : 2 ≤ z) : ∀ l : List (List ℕ), (∀ u ∈ l, IsUnit z u) →
    IsWord l.flatten ∧ l.flatten.sum = z * l.length
  | [], _ => by simp [IsWord]
  | u :: l, hu => by
    obtain ⟨g, rfl, hg, hgs⟩ := hu u (by simp)
    obtain ⟨h1, h2⟩ := units_word_sum z hz l (fun v hv => hu v (by simp [hv]))
    simp only [List.flatten_cons]
    refine ⟨isWord_append.mpr ⟨isWord_append.mpr ⟨hg, by simp [IsWord]⟩, h1⟩, ?_⟩
    simp only [List.sum_append, List.sum_cons, List.sum_nil, h2, hgs, List.length_cons, mul_succ']; omega

theorem runits_word_sum (z : ℕ) (hz : 2 ≤ z) : ∀ l : List (List ℕ), (∀ u ∈ l, IsRUnit z u) →
    IsWord l.flatten ∧ l.flatten.sum = z * l.length
  | [], _ => by simp [IsWord]
  | u :: l, hu => by
    obtain ⟨g, rfl, hg, hgs⟩ := hu u (by simp)
    obtain ⟨h1, h2⟩ := runits_word_sum z hz l (fun v hv => hu v (by simp [hv]))
    simp only [List.flatten_cons]
    refine ⟨isWord_append.mpr ⟨isWord_cons.mpr ⟨Or.inr rfl, hg⟩, h1⟩, ?_⟩
    simp only [List.sum_append, List.sum_cons, h2, hgs, List.length_cons, mul_succ']; omega

theorem isPreZ_word_sum (z L : ℕ) (hz : 2 ≤ z) (P : List ℕ) (h : IsPreZ z L P) : IsWord P ∧ P.sum = z * L := by
  obtain ⟨l, rfl, hu, rfl⟩ := h; exact units_word_sum z hz l hu

theorem isSufZ_word_sum (z m : ℕ) (hz : 2 ≤ z) (Q : List ℕ) (h : IsSufZ z m Q) : IsWord Q ∧ Q.sum = z * m := by
  obtain ⟨l, rfl, hu, rfl⟩ := h; exact runits_word_sum z hz l hu

theorem runs_snoc2 (A : List ℕ) : runs (A ++ [2]) = runs A ++ [0] := by
  rw [runs_append, show runs [2] = [0, 0] from rfl, glue_eq _ (runs_ne_nil A)]
  simp [List.dropLast_append_getLast]

theorem runs_sep (A B : List ℕ) : runs (A ++ [2] ++ B) = runs A ++ runs B := by
  rw [runs_append, runs_snoc2, glue_snoc_zero _ _ (runs_ne_nil B)]

theorem runs_le_sum (g : List ℕ) (hg : IsWord g) : ∀ v ∈ runs g, v ≤ g.sum := by
  intro v hv
  have h1 := runs_sum g hg
  have h2 : v ≤ (runs g).sum := List.le_sum_of_mem hv
  omega

theorem preZ_runs (z L : ℕ) (P : List ℕ) (h : IsPreZ z L P) : ∀ v ∈ runs P, v ≤ z - 2 := by
  obtain ⟨l, -, hu, rfl⟩ := h
  induction l with
  | nil => simp [runs]
  | cons u l ih =>
    obtain ⟨g, rfl, hg, hgs⟩ := hu u (by simp)
    intro v hv
    simp only [List.flatten_cons] at hv
    rw [runs_sep] at hv
    rcases List.mem_append.mp hv with hv | hv
    · have := runs_le_sum g hg v hv; omega
    · exact ih (fun w hw => hu w (by simp [hw])) v hv

theorem sufZ_runs (z m : ℕ) (Q : List ℕ) (h : IsSufZ z m Q) : ∀ v ∈ runs Q, v ≤ z - 2 := by
  obtain ⟨l, -, hu, rfl⟩ := h
  induction l with
  | nil => simp [runs]
  | cons u l ih =>
    obtain ⟨g, rfl, hg, hgs⟩ := hu u (by simp)
    intro v hv
    simp only [List.flatten_cons, List.cons_append, runs_cons_two] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · omega
    rw [runs_append] at hv
    rcases l with _ | ⟨u', l'⟩
    · simp only [List.flatten_nil, show runs ([] : List ℕ) = [0] from rfl] at hv
      rw [show (0 : ℕ) :: [] = [0] from rfl, glue_eq _ (runs_ne_nil g)] at hv
      simp only [add_zero, List.append_nil] at hv
      rw [List.dropLast_append_getLast] at hv
      have := runs_le_sum g hg v hv; omega
    · obtain ⟨g', rfl, _, _⟩ := hu u' (by simp)
      simp only [List.flatten_cons, List.cons_append, runs_cons_two] at hv
      rw [glue_zero_cons _ _ (runs_ne_nil g)] at hv
      rcases List.mem_append.mp hv with hv | hv
      · have := runs_le_sum g hg v hv; omega
      · have := ih (fun w hw => hu w (by simp [hw])) v
        simp only [List.flatten_cons, List.cons_append, runs_cons_two] at this
        exact this (List.mem_cons_of_mem _ hv)

theorem preZ_ctx (z L : ℕ) (P : List ℕ) (h : IsPreZ z L P) : P = [] ∨ ∃ P', P = P' ++ [2] := by
  obtain ⟨l, -, hu, rfl⟩ := h
  rcases List.eq_nil_or_concat l with rfl | ⟨l', u, rfl⟩
  · left; rfl
  · right
    obtain ⟨g, rfl, _, _⟩ := hu u (by simp)
    exact ⟨l'.flatten ++ g, by simp⟩

theorem sufZ_ctx (z m : ℕ) (Q : List ℕ) (h : IsSufZ z m Q) : Q = [] ∨ ∃ Q', Q = 2 :: Q' := by
  obtain ⟨l, -, hu, rfl⟩ := h
  rcases l with _ | ⟨u, l⟩
  · left; rfl
  · right
    obtain ⟨g, rfl, _, _⟩ := hu u (by simp)
    exact ⟨g ++ l.flatten, by simp⟩

theorem ctx_of (z L m : ℕ) (P Q : List ℕ) (hP : IsPreZ z L P) (hQ : IsSufZ z m Q) : Ctx P Q :=
  ⟨preZ_ctx z L P hP, sufZ_ctx z m Q hQ⟩

theorem e_le (z L : ℕ) (P : List ℕ) (h : IsPreZ z L P) : ∀ v ∈ (rhoP P).tail.getLast?, v ≤ z - 2 := by
  intro v hv
  have h1 := List.mem_of_getLast? hv
  have h2 : v ∈ rhoP P := List.mem_of_mem_tail h1
  unfold rhoP at h2
  split at h2
  · simp at h2
  · exact preZ_runs z L P h v (List.dropLast_subset _ h2)

theorem q_le (z m : ℕ) (Q : List ℕ) (h : IsSufZ z m Q) : ∀ v ∈ (rhoQ Q).head?, v ≤ z - 2 := by
  intro v hv
  have h1 := List.mem_of_head? hv
  unfold rhoQ at h1
  split at h1
  · simp at h1
  · exact sufZ_runs z m Q h v (List.mem_of_mem_tail h1)

/-- La zona: `x₁ 2 x₂ 2 ⋯ 2 x_r`. -/
def zone : List (List ℕ) → List ℕ
  | [] => []
  | x :: xs => x ++ xs.flatMap (fun h => 2 :: h)

theorem runs_zone : ∀ (x : List ℕ) (xs : List (List ℕ)), runs (zone (x :: xs)) = ((x :: xs).map runs).flatten
  | x, [] => by simp [zone]
  | x, y :: xs => by
    have ih := runs_zone y xs
    have e : zone (x :: y :: xs) = x ++ [2] ++ zone (y :: xs) := by simp [zone]
    rw [e, runs_sep, ih]; simp

theorem asm_rep : ∀ (xs : List (List ℕ)) (tl : List ℕ),
    asm (List.replicate xs.length [2]) xs tl = xs.flatMap (fun h => 2 :: h) ++ tl
  | [], tl => by simp [asm]
  | x :: xs, tl => by
    simp only [List.length_cons, List.replicate_succ, asm, asm_rep xs tl, List.flatMap_cons]; simp

theorem zone_append (A B : List (List ℕ)) (hA : A ≠ []) :
    zone (A ++ B) = zone A ++ B.flatMap (fun h => 2 :: h) := by
  obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil hA
  simp [zone, List.flatMap_append]

theorem asm_zone (Pre x : List ℕ) (xs : List (List ℕ)) (tl : List ℕ) :
    asm (Pre :: List.replicate xs.length [2]) (x :: xs) tl = Pre ++ zone (x :: xs) ++ tl := by
  simp only [asm, asm_rep, zone]; simp

/-- Le somme dei pezzi di una cella a un blocco: `g_L` se `gf`, il blocco, e `c` segmenti a destra. -/
def ss1 (z : ℕ) (gf : Bool) (c : ℕ) : List ℕ :=
  (if gf then [z - 2] else []) ++ [z - 1] ++ List.replicate c (z - 2)

theorem posOf_rep : ∀ (off s : ℕ) (k : ℕ),
    posOf off (List.replicate k [2]) (List.replicate k s) =
      (List.range k).map (fun i => (off + (s + 2) * i + 2, s))
  | off, s, 0 => rfl
  | off, s, k + 1 => by
    simp only [List.replicate_succ, posOf, List.sum_cons, List.sum_nil, posOf_rep (off + (2 + 0) + s) s k,
      List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
    refine ⟨by ring_nf, ?_⟩
    apply List.map_congr_left; intro i _; simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    simp only [Nat.succ_eq_add_one]; ring

/-- Forma a un blocco, con la zona. -/
theorem one_data (z K L : ℕ) (hz : 3 ≤ z) (P f Q : List ℕ) (hP : IsPreZ z L P) (hf : IsWord f)
    (hfs : f.sum = z - 1) (hQ : IsSufZ z (K - L) Q) (hLK : L ≤ K) :
    ∃ Pre xs tl, P ++ f ++ Q = Pre ++ zone xs ++ tl ∧ xs ≠ [] ∧ Ws xs ∧
      xs.map List.sum = ss1 z (decide (1 ≤ L)) (min (K - L) 2) ∧
      posOf 0 (Pre :: List.replicate (xs.length - 1) [2]) (xs.map List.sum) = pieces1 z K L ∧
      P ++ f ++ Q = asm (Pre :: List.replicate (xs.length - 1) [2]) xs tl ∧
      IsPreZ z (L - 1) Pre ∧ IsSufZ z (K - L - 2) tl ∧ Pre.isEmpty = decide (L ≤ 1) := by
  -- il lato sinistro
  have hleft : ∃ Pre ls, P ++ f = Pre ++ zone (ls ++ [f]) ∧ Ws ls ∧ ls.map List.sum = (if 1 ≤ L then [z - 2] else []) ∧
      IsPreZ z (L - 1) Pre ∧ Pre.sum = z * (L - 1) ∧ Pre.isEmpty = decide (L ≤ 1) := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · obtain ⟨l, hl, _, rfl⟩ := hP
      simp at hl; subst hl
      exact ⟨[], [], by simp [zone], by simp [Ws], by simp, ⟨[], rfl, by simp, rfl⟩, by simp, by simp⟩
    · obtain ⟨l, hl, hu, rfl⟩ := hP
      rcases List.eq_nil_or_concat l with rfl | ⟨l', u, rfl⟩
      · simp at hl; omega
      obtain ⟨g, rfl, hg, hgs⟩ := hu u (by simp)
      have hP' : IsPreZ z (L - 1) l'.flatten := ⟨l', by simp at hl; omega, fun v hv => hu v (by simp [hv]), rfl⟩
      obtain ⟨_, hs'⟩ := isPreZ_word_sum z (L - 1) (by omega) _ hP'
      have hlen : l'.length + 1 = L := by simpa using hl
      refine ⟨l'.flatten, [g], by simp [zone], by simp [Ws, hg], by simp [show 1 ≤ L by omega, hgs], hP', hs', ?_⟩
      have : l'.flatten = [] ↔ L ≤ 1 := by
        constructor
        · intro h; rw [h] at hs'; simp only [List.sum_nil] at hs'
          rcases Nat.mul_eq_zero.mp hs'.symm with h | h <;> omega
        · intro h; have : l'.length = 0 := by omega
          simp [List.length_eq_zero_iff.mp this]
      rw [Bool.eq_iff_iff]; simp only [List.isEmpty_iff, decide_eq_true_eq]; exact this
  obtain ⟨Pre, ls, hPf, hls, hlss, hPre, hPres, hPe⟩ := hleft
  -- il lato destro
  have hright : ∃ rs tl, Q = rs.flatMap (fun h => 2 :: h) ++ tl ∧ Ws rs ∧
      rs.map List.sum = List.replicate (min (K - L) 2) (z - 2) ∧ IsSufZ z (K - L - 2) tl := by
    obtain ⟨l, hl, hu, rfl⟩ := hQ
    have take_drop : ∀ k ≤ l.length, ∃ rs, (l.take k) = rs.map (fun h => 2 :: h) ∧ Ws rs ∧
        rs.map List.sum = List.replicate k (z - 2) := by
      intro k hk
      induction k with
      | zero => exact ⟨[], by simp, by simp [Ws], by simp⟩
      | succ k ih =>
        obtain ⟨rs, h1, h2, h3⟩ := ih (by omega)
        have hlt : k < l.length := by omega
        obtain ⟨h, hh, hw, hs⟩ := hu (l[k]) (List.getElem_mem hlt)
        refine ⟨rs ++ [h], by rw [List.take_add_one, h1, List.getElem?_eq_getElem hlt, hh]; simp, ?_, ?_⟩
        · intro x hx; rcases List.mem_append.mp hx with hx | hx; exact h2 x hx; simp at hx; rw [hx]; exact hw
        · simp [h3, hs, List.replicate_succ']
    obtain ⟨rs, h1, h2, h3⟩ := take_drop (min (K - L) 2) (by omega)
    refine ⟨rs, (l.drop (min (K - L) 2)).flatten, ?_, h2, h3, ?_⟩
    · conv_lhs => rw [← List.take_append_drop (min (K - L) 2) l]
      rw [List.flatten_append, h1, List.flatMap_def]
    · refine ⟨l.drop (min (K - L) 2), by simp; omega, fun v hv => hu v (List.mem_of_mem_drop hv), rfl⟩
  obtain ⟨rs, tl, hQe, hrs, hrss, htl⟩ := hright
  have heq : P ++ f ++ Q = Pre ++ zone (ls ++ [f] ++ rs) ++ tl := by
    rw [zone_append _ _ (by simp), hQe]
    simp only [List.append_assoc] at hPf ⊢
    rw [← List.append_assoc P f, hPf, List.append_assoc]
  have hmap : (ls ++ [f] ++ rs).map List.sum = ss1 z (decide (1 ≤ L)) (min (K - L) 2) := by
    simp only [List.map_append, hlss, hrss, ss1, List.map_cons, List.map_nil, hfs]
    by_cases h : 1 ≤ L <;> simp [h]
  refine ⟨Pre, ls ++ [f] ++ rs, tl, heq, by simp, ?_, hmap, ?_, ?_, hPre, htl, hPe⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hls x hx
      · simp at hx; rw [hx]; exact hf
    · exact hrs x hx
  · have hl2 : (ls ++ [f] ++ rs).length - 1 = (ss1 z (decide (1 ≤ L)) (min (K - L) 2)).length - 1 := by
      rw [← hmap, List.length_map]
    rw [hl2, hmap]
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp only [Nat.zero_sub, Nat.mul_zero] at hPres
      have : Pre = [] := by simpa using hPe
      subst this
      rcases (show K = 0 ∨ K = 1 ∨ 2 ≤ K by omega) with hK | hK | hK
      · subst hK; simp [ss1, pieces1, posOf]
      · subst hK; simp [ss1, pieces1, posOf]; omega
      · simp [ss1, pieces1, posOf, show min K 2 = 2 by omega, show 1 ≤ K by omega, hK]
        ring_nf; omega
    · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hPres
      rcases (show K - (L' + 1) = 0 ∨ K - (L' + 1) = 1 ∨ 2 ≤ K - (L' + 1) by omega) with hK | hK | hK
      · simp [ss1, pieces1, posOf, hK, hPres, show ¬ L' + 1 + 1 ≤ K by omega, show ¬ L' + 1 + 2 ≤ K by omega]
        ring_nf; omega
      · simp [ss1, pieces1, posOf, hK, hPres, show L' + 1 + 1 ≤ K by omega, show ¬ L' + 1 + 2 ≤ K by omega]
        ring_nf; omega
      · simp [ss1, pieces1, posOf, show min (K - (L' + 1)) 2 = 2 by omega, hPres, show L' + 1 + 1 ≤ K by omega,
          show L' + 1 + 2 ≤ K by omega]
        ring_nf; omega
  · obtain ⟨x, xs', hxs⟩ := List.exists_cons_of_ne_nil (show ls ++ [f] ++ rs ≠ [] by simp)
    rw [hxs, List.length_cons, Nat.add_sub_cancel, asm_zone, ← hxs]; exact heq

end Crank.CA
