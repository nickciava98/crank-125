import Crank.Fuse
import Crank.Instances
/-!
**Teorema CC, parte 1** (formale): per ogni `k ≥ 1` ogni cella di `W_{5k+4}` è valida.
Per `k = 1, 2` con `decide +kernel` (`Crank.Instances`), per `k ≥ 3` dalla riduzione ai modelli.
-/
namespace Crank

/-- Il controllo finito delle tre celle fuse (preprint §4.5, «Le fusioni»): i valori della cella con `Q = (2111)^m`
e quelli della cella con `Q = 221 (2111)^(m-1)`, che hanno la costante del Lemma L più piccola di 1. -/
def fusedOK (Pe : Bool) (e : Option ℕ) : Bool :=
  aok 2 (avals Pe false e (some 3) (fills.map runs) ++ (avals Pe false e (some 0) (fills.map runs)).map (sh (-1)))

theorem fusedOK_L0 : fusedOK true none = true := by decide
theorem fusedOK_1112 : fusedOK false none = true := by decide
theorem fusedOK_122 : fusedOK false (some 0) = true := by decide

theorem vals_tag (C D : List (List ℕ × List ℕ)) :
    vals (C.map (fun km => (0 :: km.1, km.2)) ++ D.map (fun km => (1 :: km.1, km.2))) =
      valsW (C.map Prod.snd) ++ valsW (D.map Prod.snd) := by
  rw [vals_eq]; simp [valsW, List.filter_append, List.map_map, Function.comp_def]

theorem valsW_cell (L m : ℕ) (P Q : List ℕ) (hP : IsPre L P) (hQ : IsSuf m Q)
    (hcP : (rhoP P).tail.IsChain (· ≤ ·)) (hcQ : (rhoQ Q).IsChain (· ≤ ·)) (hs : (P.sum + Q.sum) % 5 = 0) :
    valsW (fills.map (fun f => P ++ f ++ Q)) =
      (avals (ctxOf P Q).1 (ctxOf P Q).2.2.1 (ctxOf P Q).2.1 (ctxOf P Q).2.2.2 (fills.map runs)).map
        (sh (CPQ P Q)) := by
  apply valsW_rel
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply List.forall₂_same.mpr
  intro f hf
  obtain ⟨e1, e2⟩ := member_rel L m P f Q hP hQ (fill_word hf)
    (by simp only [List.sum_append, fill_sum hf]; omega) hcP hcQ
  exact ⟨e1, fun _ => e2⟩

theorem CPQ_Q2 (P : List ℕ) (m : ℕ) (hm : 2 ≤ m) :
    CPQ P ([2, 2, 1] ++ rep [2, 1, 1, 1] (m - 1)) = CPQ P (rep [2, 1, 1, 1] m) - 1 := by
  have h1 : rep [2, 1, 1, 1] m ≠ [] := by
    rw [rep_eq]; obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩; simp [List.replicate_succ]
  have h2 : [2, 2, 1] ++ rep [2, 1, 1, 1] (m - 1) ≠ [] := by simp
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  unfold CPQ
  rw [if_neg h1, if_neg h2, rhoQ_Q1, rhoQ_Q2]
  simp only [show j + 2 - 1 = j + 1 by omega, List.replicate_succ', List.getLastD_eq_getLast?,
    List.getLast?_append, List.getLast?_singleton]
  simp; ring

theorem valid_fused_gen (k L : ℕ) (P : List ℕ) (hP : IsPre L P) (hk : L + 2 ≤ k)
    (hcP : (rhoP P).tail.IsChain (· ≤ ·)) (hok : fusedOK P.isEmpty (rhoP P).tail.getLast? = true) :
    valid ((members k (P ++ [1, 1, 1, 1] ++ rep [2, 1, 1, 1] (k - L))).map (fun km => (0 :: km.1, km.2)) ++
      (members k (P ++ [1, 1, 1, 1] ++ [2, 2, 1] ++ rep [2, 1, 1, 1] (k - L - 1))).map
        (fun km => (1 :: km.1, km.2))) = true := by
  set m := k - L with hmdef
  have hf1 : [1, 1, 1, 1] ∈ fills := by decide
  have hQ1 := isSuf_Q1 m
  have hQ2 := isSuf_Q2 m (by omega)
  have e2 : P ++ [1, 1, 1, 1] ++ [2, 2, 1] ++ rep [2, 1, 1, 1] (k - L - 1) =
      P ++ [1, 1, 1, 1] ++ ([2, 2, 1] ++ rep [2, 1, 1, 1] (m - 1)) := by simp [hmdef]
  rw [e2, members_one k L P _ _ hP hf1 (blocksG_single k L _ (free_PfQ k L m P _ _ hP hf1 hQ1 (by omega))),
    members_one k L P _ _ hP hf1 (blocksG_single k L _ (free_PfQ k L m P _ _ hP hf1 hQ2 (by omega))),
    valid_eq, vals_tag]
  have hcQ1 : (rhoQ (rep [2, 1, 1, 1] m)).IsChain (· ≤ ·) := by
    rw [rhoQ_Q1]; exact List.isChain_replicate_of_rel m (le_refl 3)
  have hcQ2 : (rhoQ ([2, 2, 1] ++ rep [2, 1, 1, 1] (m - 1))).IsChain (· ≤ ·) := by
    rw [rhoQ_Q2]
    obtain ⟨j, hj⟩ : ∃ j, m - 1 = j + 1 := ⟨m - 2, by omega⟩
    rw [hj, List.replicate_succ]
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨by norm_num, by norm_num, List.isChain_replicate_of_rel (j + 1) (le_refl 3)⟩
  have hs1 : (P.sum + (rep [2, 1, 1, 1] m).sum) % 5 = 0 := by
    rw [isPre_sum L P hP, isSuf_sum m _ hQ1]; omega
  have hs2 : (P.sum + ([2, 2, 1] ++ rep [2, 1, 1, 1] (m - 1)).sum) % 5 = 0 := by
    rw [isPre_sum L P hP, isSuf_sum m _ hQ2]; omega
  simp only [List.map_map, Function.comp_def]
  have hfl : fills.length = 5 := by decide
  rw [List.length_append, List.length_map, List.length_map, hfl,
    valsW_cell L m P _ hP hQ1 hcP hcQ1 hs1, valsW_cell L m P _ hP hQ2 hcP hcQ2 hs2, CPQ_Q2 P m (by omega)]
  have hsh : ∀ A : List ℕ, A.map (sh (CPQ P (rep [2, 1, 1, 1] m) - 1)) =
      (A.map (sh (-1))).map (sh (CPQ P (rep [2, 1, 1, 1] m))) := by
    intro A; rw [List.map_map]; apply List.map_congr_left; intro v _
    simp only [Function.comp_apply, sh_sh]; congr 1
  rw [hsh, ← List.map_append, show (5 + 5) / 5 = 2 by norm_num, aok_sh]
  · have hne1 : (rep [2, 1, 1, 1] m).isEmpty = false := by
      rw [rep_eq]; obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩; rw [hj]; simp [List.replicate_succ]
    have hq1 : (rhoQ (rep [2, 1, 1, 1] m)).head? = some 3 := by
      rw [rhoQ_Q1]; obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩; rw [hj]; simp [List.replicate_succ]
    have hq2 : (rhoQ ([2, 2, 1] ++ rep [2, 1, 1, 1] (m - 1))).head? = some 0 := by rw [rhoQ_Q2]; simp
    unfold ctxOf
    rw [hne1, hq1, hq2]
    simpa [fusedOK] using hok
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact avals_lt _ _ _ _ _ v hv
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv; exact sh_lt _ _

theorem isPre_nil : IsPre 0 [] := ⟨[], rfl, by simp, rfl⟩
theorem isPre_1112 : IsPre 1 [1, 1, 1, 2] := ⟨[[1, 1, 1, 2]], rfl, by simp [units], by simp⟩
theorem isPre_122 : IsPre 1 [1, 2, 2] := ⟨[[1, 2, 2]], rfl, by simp [units], by simp⟩

/-- Le celle fuse sono valide. -/
theorem valid_fused (k : ℕ) (hk : 3 ≤ k) (p q : List ℕ) (hpq : (p, q) ∈ fusions k) :
    valid ((members k p).map (fun km => (0 :: km.1, km.2)) ++ (members k q).map (fun km => (1 :: km.1, km.2))) =
      true := by
  have hf : fusions k = [(([] : List ℕ), 0), ([1, 1, 1, 2], 1), ([1, 2, 2], 1)].map fun PL =>
      (PL.1 ++ [1, 1, 1, 1] ++ rep [2, 1, 1, 1] (k - PL.2),
       PL.1 ++ [1, 1, 1, 1] ++ [2, 2, 1] ++ rep [2, 1, 1, 1] (k - PL.2 - 1)) := by
    unfold fusions; rw [if_neg (by omega), if_pos (by omega)]
  rw [hf] at hpq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hpq
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact valid_fused_gen k 0 [] isPre_nil (by omega) List.IsChain.nil fusedOK_L0
  · exact valid_fused_gen k 1 _ isPre_1112 (by omega) (by rw [rhoP_tail_1112]; exact List.IsChain.nil)
      (by rw [rhoP_tail_1112]; exact fusedOK_1112)
  · exact valid_fused_gen k 1 _ isPre_122 (by omega) (by rw [rhoP_tail_122]; exact List.isChain_singleton _)
      (by rw [rhoP_tail_122]; exact fusedOK_122)

theorem valid_nil : valid [] = true := by decide

/-- Le celle non fuse sono valide, o sono una delle tre celle che la tabella delle fusioni unisce. -/
theorem valid_members (k : ℕ) (hk : 3 ≤ k) (w : List ℕ) (hw : IsWord w) (hws : w.sum = 5 * k + 4)
    (hnone : ∀ pq ∈ fusions k, ¬ (pq.1 = base k w ∨ pq.2 = base k w)) : valid (members k w) = true := by
  rcases hF : free k w with _ | ⟨a, F'⟩
  · have : blocksG k w = [] := by simp [blocksG, hF]
    simp [members, this, valid_nil]
  have hne : free k w ≠ [] := by rw [hF]; simp
  set L := (free k w).head hne
  set R := (free k w).getLast hne
  have hLm : L ∈ free k w := List.head_mem hne
  have hRm : R ∈ free k w := List.getLast_mem hne
  have hLh : (free k w).head? = some L := List.head?_eq_some_head hne
  have hRh : (free k w).getLast? = some R := List.getLast?_eq_some_getLast hne
  have hL : ∀ j ∈ free k w, L ≤ j := head_le _ (free_pairwise k w) L hLh
  have hR : ∀ j ∈ free k w, j ≤ R := le_last _ (free_pairwise k w) R hRh
  have hLk := ((mem_free k w L).mp hLm).1
  by_cases hLR : L = R
  · have hall : ∀ j ∈ free k w, j = L := fun j hj => le_antisymm (hLR ▸ hR j hj) (hL j hj)
    obtain ⟨P, f, Q, rfl, hP, hf, hQ⟩ := decomp1 k L w hw hws hLm hall
    have hG := blocksG_single k L _ (fun j => ⟨hall j, fun h => h ▸ hLm⟩)
    rw [members_one k L P f Q hP hf hG] at ⊢
    rcases valid_one k L hLk P Q hP hQ (fills.map (fun f => ([fidx f], P ++ f ++ Q))) (by simp)
      (by simp [fills, wordsOf])
      with h | ⟨hPL, hQe⟩
    · exact h
    · exfalso
      have hb := base_one k L P f Q hP hf hG
      have hf2 : fusions k = [(([] : List ℕ), 0), ([1, 1, 1, 2], 1), ([1, 2, 2], 1)].map fun PL =>
          (PL.1 ++ [1, 1, 1, 1] ++ rep [2, 1, 1, 1] (k - PL.2),
           PL.1 ++ [1, 1, 1, 1] ++ [2, 2, 1] ++ rep [2, 1, 1, 1] (k - PL.2 - 1)) := by
        unfold fusions; rw [if_neg (by omega), if_pos (by omega)]
      have key : ∀ PL ∈ [(([] : List ℕ), 0), ([1, 1, 1, 2], 1), ([1, 2, 2], 1)], PL.1 = P → PL.2 = L → False := by
        intro PL hPL h1 h2
        apply hnone _ (by rw [hf2]; exact List.mem_map.mpr ⟨PL, hPL, rfl⟩)
        left; rw [hb, hQe, h1, h2]
      rcases hPL with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact key ([], 0) (by simp) h1.symm h2.symm
      · exact key ([1, 1, 1, 2], 1) (by simp) h1.symm h2.symm
      · exact key ([1, 2, 2], 1) (by simp) h1.symm h2.symm
  · have hlt : L < R := lt_of_le_of_ne (hL R hRm) hLR
    obtain ⟨P, f, M, g, Q, rfl, hP, hf, hg, hQ, hM, hMs⟩ := decomp2 k L R w hw hws hLm hRm hlt hL hR
    have hG := blocksG_two k L R _ hLh hRh hLR
    obtain ⟨h1, h2⟩ := members_two k L R P f M g Q hP hf hg hM hMs hlt hG
    exact valid_two k L R P M Q hP hQ hM hMs hlt ((mem_free _ _ R).mp hRm).1 _ h1 h2

/-- **Teorema CC, parte 1**, per `k ≥ 3`. -/
theorem cell_valid (k : ℕ) (hk : 3 ≤ k) (w : List ℕ) (hw : w ∈ wordsOf (5 * k + 4)) : valid (cell k w) = true := by
  obtain ⟨hw1, hw2⟩ := (mem_wordsOf _ w).mp hw
  rcases heq : (fusions k).find? (fun pq => decide (pq.1 = base k w ∨ pq.2 = base k w)) with _ | ⟨p, q⟩
  · simp only [cell, heq]
    apply valid_members k hk w hw1 hw2
    intro pq hpq h
    have := List.find?_eq_none.mp heq pq hpq
    simp only [decide_eq_true_eq] at this
    exact this h
  · simp only [cell, heq]
    exact valid_fused k hk p q (List.mem_of_find?_eq_some heq)

/-- **Teorema CC, parte 1** (formale): per ogni `k ≥ 1` tutte le celle di `W_{5k+4}` sono valide. -/
theorem allValid_of (k : ℕ) (hk : 1 ≤ k) : allValid k = true := by
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · exact valid_k1
  · exact valid_k2
  · unfold allValid
    rw [List.all_eq_true]
    exact fun w hw => cell_valid k hk3 w hw

end Crank
