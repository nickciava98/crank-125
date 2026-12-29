import Crank.Asd
/-!
**Teorema CC** (preprint §4), formale: per ogni `k ≥ 1`, ogni cella di `W_{5k+4}` è valida e la statistica `s` ha
cinque classi uguali su `E_{5k+4}`. Oltre agli assiomi standard: il teorema di Atkin e Swinnerton-Dyer (assioma) e 6 controlli `native_decide`
(fiducia nel compilatore: `CertD0..4`, `good_2`).
-/
namespace Crank

theorem card_words_eq (n : ℕ) (hn : 1 ≤ n) (P : ℤ → Prop) [DecidablePred P] :
    ((wordsOf n).filter (fun w => ordered w && decide (P (rk w)))).length =
      (Finset.univ.filter (fun π : Nat.Partition n => P (drank π))).card := by
  classical
  rw [← List.toFinset_card_of_nodup ((wordsOf_nodup n).filter _)]
  have hS : ∀ w ∈ ((wordsOf n).filter (fun w => ordered w && decide (P (rk w)))).toFinset,
      IsWord w ∧ w.sum = n ∧ ordered w = true ∧ P (rk w) := by
    intro w hw
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨h1, h2, h3⟩ := hw
    exact ⟨((mem_wordsOf n w).mp h1).1, ((mem_wordsOf n w).mp h1).2, h2, h3⟩
  apply Finset.card_bij (fun w hw => psi n w (hS w hw).1 (hS w hw).2.1)
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hS w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [drank_psi n hn w h1 h2 h3]; exact h4
  · intro w hw w' hw' h
    obtain ⟨h1, _, h3, _⟩ := hS w hw
    obtain ⟨h1', _, h3', _⟩ := hS w' hw'
    exact psParts_inj w w' h1 h1' h3 h3' (congrArg Nat.Partition.parts h)
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have hpsi : psi n (toWord π) (toWord_word π) (toWord_sum π) = π := Nat.Partition.ext (psParts_toWord π)
    have hrk : rk (toWord π) = drank π := by
      rw [← drank_psi n hn _ (toWord_word π) (toWord_sum π) (toWord_ordered π), hpsi]
    refine ⟨toWord π, ?_, hpsi⟩
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(mem_wordsOf n _).mpr ⟨toWord_word π, toWord_sum π⟩, toWord_ordered π, by rw [hrk]; exact hπ⟩

/-- Atkin e Swinnerton-Dyer, letto sulle parole ordinate. -/
theorem asd_words (n : ℕ) (hn : n % 5 = 4) (i : ℕ) (hi : i < 5) :
    5 * ((wordsOf n).filter (fun w => ordered w && decide ((rk w % 5).toNat = i))).length =
      ((wordsOf n).filter ordered).length := by
  have h1 := card_words_eq n (by omega) (fun z => (z % 5).toNat = i)
  have h2 := card_words_eq n (by omega) (fun _ => True)
  simp only [decide_true, Bool.and_true] at h2
  rw [h1, h2, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ]
  exact atkin_swinnerton_dyer n hn i hi

theorem sum_ind (l : List (List ℕ)) (q : List ℕ → Bool) :
    (l.map (fun y => if q y then 1 else 0)).sum = (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : q a <;> simp [List.filter_cons, h, ih] <;> omega

theorem E_len (k : ℕ) : (E k).length + ((wordsOf (5 * k + 4)).filter ordered).length =
    (wordsOf (5 * k + 4)).length := by
  have := List.length_eq_length_filter_add (l := wordsOf (5 * k + 4)) ordered
  unfold E; omega

theorem good_1 : Good 1 := by unfold Good; decide +kernel
theorem good_2 : Good 2 := by unfold Good; native_decide

theorem good (k : ℕ) (hk : 1 ≤ k) : Good k := by
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · exact good_1
  · exact good_2
  · exact good_of k hk3

/-- **Teorema CC, parte 2** (formale): le cinque classi di `s` su `E_{5k+4}` hanno la stessa taglia. -/
theorem cc_classes (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i < 5) :
    5 * ((E k).filter (fun x => s k x = i)).length = (E k).length := by
  have ht := total_sum k (good k hk) i hi
  have hasd := asd_words (5 * k + 4) (by omega) i hi
  have hE := E_len k
  rw [sum_split _ ordered] at ht
  have e1 : ((wordsOf (5 * k + 4)).filter ordered).map (hval k i) =
      ((wordsOf (5 * k + 4)).filter ordered).map (fun y => if decide ((rk y % 5).toNat = i) then 1 else 0) := by
    apply List.map_congr_left; intro y hy; simp [hval, (List.mem_filter.mp hy).2]
  have e2 : ((wordsOf (5 * k + 4)).filter (fun y => !ordered y)).map (hval k i) =
      (E k).map (fun y => if decide (s k y = i) then 1 else 0) := by
    unfold E
    apply List.map_congr_left; intro y hy
    have := (List.mem_filter.mp hy).2; simp only [Bool.not_eq_true'] at this
    simp [hval, this]
  rw [e1, e2, sum_ind, sum_ind, List.filter_filter] at ht
  have e3 : (wordsOf (5 * k + 4)).filter (fun w => decide ((rk w % 5).toNat = i) && ordered w) =
      (wordsOf (5 * k + 4)).filter (fun w => ordered w && decide ((rk w % 5).toNat = i)) := by
    apply List.filter_congr; intro w _; exact Bool.and_comm _ _
  rw [e3] at ht
  omega

/-- **Teorema CC** (formale), nella forma di `classes`: le cinque classi valgono `|E_{5k+4}|/5`. -/
theorem cc (k : ℕ) (hk : 1 ≤ k) : allValid k = true ∧ classes k = List.replicate 5 ((E k).length / 5) := by
  refine ⟨allValid_of k hk, ?_⟩
  apply List.ext_getElem (by simp [classes])
  intro i h1 h2
  simp only [classes, List.length_map, List.length_range] at h1
  simp only [classes, List.getElem_map, List.getElem_range, List.getElem_replicate]
  have := cc_classes k hk i h1
  omega

end Crank
