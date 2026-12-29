import Crank.CA.Model
/-!
Riduzione al modello: in una cella le ordinate sono al più quelle del modello del suo contesto (Lemma L′).
-/
namespace Crank.CA
open Crank

theorem nOrd_eq (C : List (List ℕ × List ℕ)) : nOrd C = ((C.map Prod.snd).filter ordered).length := by
  simp [nOrd, List.filter_map, Function.comp_def]

theorem ss1_ne (z : ℕ) (gf : Bool) (c : ℕ) : ∃ s ss, ss1 z gf c = s :: ss := by
  unfold ss1; cases gf <;> simp

theorem blk_ss1 (z : ℕ) (gf : Bool) (c : ℕ) : z - 1 ∈ ss1 z gf c := by
  unfold ss1; cases gf <;> simp

/-- Cella a un blocco: struttura e limite delle ordinate. -/
theorem one_bound (z K L : ℕ) (hz : 3 ≤ z) (x P f Q : List ℕ) (hx : x = P ++ f ++ Q) (hP : IsPreZ z L P)
    (hf : IsWord f) (hfs : f.sum = z - 1) (hQ : IsSufZ z (K - L) Q) (hLK : L ≤ K)
    (hpc : pieces z K x = pieces1 z K L) :
    (∃ gs xs tl, IsAsm z K x gs xs tl) ∧
    (cell z K x).length = ((ss1 z (decide (1 ≤ L)) (min (K - L) 2)).map fun s => (wordsOf s).length).prod ∧
    ∃ e q, nOrd (cell z K x) ≤
      cnt1 (decide (L ≤ 1)) e q (ss1 z (decide (1 ≤ L)) (min (K - L) 2)) ∧
      (L ≤ 1 → e = none) ∧ (∀ v ∈ e, v ≤ z - 2) ∧ (∀ v ∈ q, v ≤ z - 2) ∧ (q ≠ none → 3 ≤ K - L) := by
  obtain ⟨Pre, xs, tl, heq, hne, hWs, hmap, hpos, hasm, hPre, htl, hPe⟩ := one_data z K L hz P f Q hP hf hfs hQ hLK
  subst hx
  obtain ⟨hPw, _⟩ := isPreZ_word_sum z (L - 1) (by omega) Pre hPre
  obtain ⟨htw, _⟩ := isSufZ_word_sum z (K - L - 2) (by omega) tl htl
  set gs := Pre :: List.replicate (xs.length - 1) [2]
  have hgs : Ws gs := by
    intro g hg; rcases List.mem_cons.mp hg with rfl | hg; exact hPw
    rw [List.eq_of_mem_replicate hg]; simp [IsWord]
  have hgl : gs.length = xs.length := by
    simp only [gs, List.length_cons, List.length_replicate]
    have : xs.length ≠ 0 := by simpa using hne
    omega
  have hd : IsAsm z K (P ++ f ++ Q) gs xs tl :=
    ⟨hasm, hgs, hWs, htw, hgl, by rw [hpc, hpos], by rw [hmap]; exact blk_ss1 z _ _⟩
  have hlenC : (cell z K (P ++ f ++ Q)).length =
      ((ss1 z (decide (1 ≤ L)) (min (K - L) 2)).map fun s => (wordsOf s).length).prod := by
    have hcw := cw_asm z K gs xs tl (hasm ▸ hd)
    rw [← hasm] at hcw
    rw [show (cell z K (P ++ f ++ Q)).length = (cw z K (P ++ f ++ Q)).length by simp [cw], hcw, List.length_map,
      tuples_length, hmap]
  refine ⟨⟨gs, xs, tl, hd⟩, hlenC, (rhoP Pre).tail.getLast?, (rhoQ tl).head?, ?_, ?_, e_le z (L - 1) Pre hPre,
    q_le z (K - L - 2) tl htl, ?_⟩
  · have hcw := cw_asm z K gs xs tl (hasm ▸ hd)
    rw [nOrd_eq, ← hasm] at *
    change ((cw z K (P ++ f ++ Q)).filter ordered).length ≤ _
    rw [← hasm] at hcw
    rw [hcw, List.filter_map, List.length_map, ← hmap]
    obtain ⟨s, ss, hss⟩ := ss1_ne z (decide (1 ≤ L)) (min (K - L) 2)
    rw [hmap, hss, ← cnt1_spec, ← hss, ← hmap]
    apply filter_len_mono
    intro fs hfs ho
    obtain ⟨hfw, hfss⟩ := (mem_tuples _ fs).mp hfs
    have hlen : fs.length = xs.length := by rw [← List.length_map (f := List.sum), hfss, List.length_map]
    obtain ⟨g1, fs', rfl⟩ := List.exists_cons_of_ne_nil (show fs ≠ [] by rintro rfl; exact hne (List.length_eq_zero_iff.mp (by simpa using hlen.symm)))
    have ha : asm gs (g1 :: fs') tl = Pre ++ zone (g1 :: fs') ++ tl := by
      simp only [gs]; rw [show xs.length - 1 = fs'.length by simp at hlen; omega, asm_zone]
    simp only [Function.comp_apply] at ho
    rw [ha] at ho
    have := ordered_imp_mokB Pre (zone (g1 :: fs')) tl (ctx_of z (L - 1) (K - L - 2) Pre tl hPre htl) ho
    rw [hPe, runs_zone] at this
    exact this
  · intro hL
    have : Pre = [] := by
      have := hPe; simp only [decide_eq_true hL] at this; simpa using this
    rw [this]; rfl
  · intro hq
    obtain ⟨l, hl, hu, rfl⟩ := htl
    rcases l with _ | ⟨u, l⟩
    · simp [rhoQ] at hq
    · simp at hl; omega

end Crank.CA
