import Crank.CA.Reduce
/-!
Teorema CA, parte 1: ogni cella ha al più `|C|/t` parole ordinate, dati i certificati finiti.
-/
namespace Crank.CA
open Crank

theorem all_spec {α : Type} {l : List α} {p : α → Bool} (h : l.all p = true) {a : α} (ha : a ∈ l) : p a = true :=
  List.all_eq_true.mp h a ha

theorem or_spec {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  cases a <;> cases b <;> simp_all

theorem chk1_spec (z t K0 : ℕ) (h : chk1 z t K0 = true) (gf pe : Bool) (c : ℕ) (hc : c < 3)
    (ha : allowed K0 gf pe c = true) (e q : Option ℕ) (he : e ∈ (if pe then [none] else eOpts z))
    (hq : q ∈ (if c = 2 then eOpts z else [none])) :
    t * cnt1 pe e q (ss1 z gf c) ≤ ((ss1 z gf c).map fun s => (wordsOf s).length).prod := by
  have h2 := all_spec h (a := gf) (by cases gf <;> simp)
  have h3 := all_spec h2 (a := pe) (by cases pe <;> simp)
  have h4 := or_spec (all_spec h3 (a := c) (List.mem_range.mpr hc)) ha
  exact of_decide_eq_true (all_spec (all_spec h4 he) hq)

theorem pre_nil (z L : ℕ) (hz : 2 ≤ z) (P : List ℕ) (hP : IsPreZ z L P) (h : P = []) : L = 0 := by
  have := (isPreZ_word_sum z L hz P hP).2
  rw [h] at this; simp at this
  rcases this with h | h <;> omega

theorem suf_ne (z m : ℕ) (hz : 2 ≤ z) (Q : List ℕ) (hQ : IsSufZ z m Q) (hm : 1 ≤ m) : Q ≠ [] := by
  intro h
  have := (isSufZ_word_sum z m hz Q hQ).2
  rw [h] at this; simp at this
  rcases this with h | h <;> omega

theorem one_good (z t K0 K : ℕ) (hz : 3 ≤ z) (hK : K0 ≤ K) (h1 : chk1 z t K0 = true) (x : List ℕ) (L : ℕ)
    (P f Q : List ℕ) (hx : x = P ++ f ++ Q) (hP : IsPreZ z L P) (hf : IsWord f) (hfs : f.sum = z - 1)
    (hQ : IsSufZ z (K - L) Q) (hLK : L ≤ K) (hpc : pieces z K x = pieces1 z K L) :
    (∃ gs xs tl, IsAsm z K x gs xs tl) ∧ t * nOrd (cell z K x) ≤ (cell z K x).length := by
  obtain ⟨hd, hlen, e, q, hb, he0, he, hq, hq3⟩ := one_bound z K L hz x P f Q hx hP hf hfs hQ hLK hpc
  refine ⟨hd, ?_⟩
  rw [hlen]
  refine le_trans (Nat.mul_le_mul_left t hb) (chk1_spec z t K0 h1 _ _ _ (by omega) ?_ e q ?_ ?_)
  · unfold allowed
    rcases (show L = 0 ∨ L = 1 ∨ 2 ≤ L by omega) with rfl | rfl | hL
    · simp; omega
    · simp; omega
    · have : ¬ L ≤ 1 := by omega
      have : 1 ≤ L := by omega
      simp [*]
  · split_ifs with hh
    · rw [he0 (of_decide_eq_true hh)]; simp
    · exact mem_eOpts z e he (by omega)
  · split_ifs with hh
    · exact mem_eOpts z q hq (by omega)
    · rcases q with _ | v
      · simp
      · exact absurd (by have := hq3 (by simp); omega) hh

def ctxOf (P Q : List ℕ) : Bool × Option ℕ × Bool × Option ℕ := (P.isEmpty, (rhoP P).tail.getLast?, false, (rhoQ Q).head?)

theorem ctxOf_mem (z L m : ℕ) (hz : 3 ≤ z) (P Q : List ℕ) (hP : IsPreZ z L P) (hQ : IsSufZ z m Q) :
    ctxOf P Q ∈ ctxs2 z := by
  simp only [ctxs2, ctxOf, List.mem_flatMap, List.mem_map]
  refine ⟨(P.isEmpty, (rhoP P).tail.getLast?), ?_, (rhoQ Q).head?, mem_eOpts z _ (q_le z m Q hQ) (by omega), rfl⟩
  rcases P with _ | ⟨a, P⟩
  · simp [ctxLs, rhoP_nil]
  · simp only [ctxLs, List.isEmpty_cons, List.mem_cons, List.mem_map]
    right; exact ⟨_, mem_eOpts z _ (e_le z L _ hP) (by omega), rfl⟩

theorem ctxOf_small (z L m A : ℕ) (P Q : List ℕ) (hP : IsPreZ z L P) (hQ : IsSufZ z m Q) (hA : z - 2 ≤ A) :
    ctxSmall A (ctxOf P Q) :=
  ⟨fun v hv => le_trans (e_le z L P hP v hv) hA, fun v hv => le_trans (q_le z m Q hQ v hv) hA⟩

theorem ctxs2_mem (z : ℕ) (c : Bool × Option ℕ × Bool × Option ℕ) (h : c ∈ ctxs2 z) :
    (c.1, c.2.1) ∈ ctxLs z ∧ c.2.2.2 ∈ eOpts z := by
  simp only [ctxs2, List.mem_flatMap, List.mem_map] at h
  obtain ⟨pe, hpe, q, hq, rfl⟩ := h
  exact ⟨hpe, hq⟩

theorem fin1_eq (q : Fin 1 → ℕ) : q = ![q 0] := by funext i; fin_cases i; rfl
theorem fin2_eq (q : Fin 2 → ℕ) : q = ![q 0, q 1] := by funext i; fin_cases i <;> rfl

theorem two_good (z t K : ℕ) (exc : Bool) (hz : 3 ≤ z) (hexc : exc = true → 2 ≤ K) (h0 : chkC0 z t exc = true)
    (hC1 : chkC1 z t = true) (hD : chkD z t = true) (x : List ℕ) (L R : ℕ) (P f M g Q : List ℕ)
    (hx : x = P ++ f ++ M ++ g ++ Q) (hP : IsPreZ z L P) (hf : IsWord f) (hfs : f.sum = z - 1) (hg : IsWord g)
    (hgs : g.sum = z - 1) (hQ : IsSufZ z (K - R) Q) (hM : IsWord M) (hMs : M.sum + (z - 1) = z * (R - L))
    (hLR : L < R) (hRK : R ≤ K) (hpc : pieces z K x = [(z * L, z - 1), (z * R, z - 1)]) :
    (∃ gs xs tl, IsAsm z K x gs xs tl) ∧ t * nOrd (cell z K x) ≤ (cell z K x).length := by
  obtain ⟨hd, hlen, hb⟩ := two_bound z K L R hz x P f M g Q hx hP hf hfs hg hgs hQ hM hMs hLR hpc
  refine ⟨hd, ?_⟩
  rw [hlen]
  refine le_trans (Nat.mul_le_mul_left t hb) ?_
  set c := ctxOf P Q with hc
  have hmem := ctxOf_mem z L (K - R) hz P Q hP hQ
  change t * ((pairs z).filter (fun fg => mokB c.1 c.2.1 c.2.2.2 (runs (fg.1 ++ M ++ fg.2)))).length ≤ _
  have hRL : z ≤ z * (R - L) := Nat.le_mul_of_pos_right z (by omega)
  obtain ⟨y, us, hMr⟩ := runs_cons_eq M
  have hMsum := runs_sum M hM
  rw [hMr] at hMsum
  rcases us with _ | ⟨u, _ | ⟨u2, us⟩⟩
  · -- C0
    simp at hMsum
    rw [count_C0 z M y hMr c]
    obtain ⟨p, hT, hp⟩ := lemmaT (2 * (z - 1)) ![y]
    have hms : ∀ R ∈ ms0 z, Tm.small (2 * (z - 1)) R := by
      intro R hR; obtain ⟨fg, hfg, rfl⟩ := List.mem_map.mp hR
      exact small_rC0 z _ _ (mem_pairs hfg).1 (mem_pairs hfg).2
    rw [cntM_equiv hT c (ctxOf_small z L (K - R) _ P Q hP hQ (by omega)) _ hms, fin1_eq p]
    have hp0 := hp 0
    have hy1 : 1 ≤ p 0 := ((hT.2.1 0 1 (by omega)).mp (by simp; omega))
    have h2 := all_spec (all_spec h0 hmem) (a := p 0) (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
      decide_eq_true_eq] at h2
    rcases h2 with (h2 | h2) | h2
    · omega
    · exfalso
      obtain ⟨⟨⟨hex, hp1⟩, hPe⟩, hqn⟩ := h2
      have hy : ¬ 2 ≤ y := fun h => by have := (hT.2.1 0 2 (by omega)).mp (by simpa using h); omega
      have hL0 : L = 0 := pre_nil z L (by omega) P hP (List.isEmpty_iff.mp hPe)
      have hR1 : R - L = 1 := by
        have : z * (R - L) = z * 1 := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have hQne := suf_ne z (K - R) (by omega) Q hQ (by have := hexc hex; omega)
      have := rhoQ_ne_nil Q (ctx_of z L (K - R) P Q hP hQ) hQne
      simp only [ctxOf] at hqn
      rcases hr : rhoQ Q with _ | ⟨a, r⟩
      · exact this hr
      · rw [hr] at hqn; simp at hqn
    · exact h2
  · -- C1
    rw [count_C1 z M y u hMr c]
    obtain ⟨p, hT, hp⟩ := lemmaT (z - 1) ![y, u]
    have hms : ∀ R ∈ ms1 z, Tm.small (z - 1) R := by
      intro R hR; obtain ⟨fg, hfg, rfl⟩ := List.mem_map.mp hR
      exact small_rC1 z _ _ (mem_pairs hfg).1 (mem_pairs hfg).2
    rw [cntM_equiv hT c (ctxOf_small z L (K - R) _ P Q hP hQ (by omega)) _ hms, fin2_eq p, cntM_C1]
    have := hp 0; have := hp 1
    exact of_decide_eq_true (all_spec (all_spec (all_spec hC1 hmem) (a := p 0) (List.mem_range.mpr (by omega)))
      (a := p 1) (List.mem_range.mpr (by omega)))
  · -- D
    set us' := u :: u2 :: us with hus'
    set I := us'.dropLast with hI
    set xl := us'.getLast (by simp [hus']) with hxdef
    have hsplit : us' = I ++ [xl] := (List.dropLast_append_getLast _).symm
    have hIne : I ≠ [] := by simp [hI, hus']
    have hM' : runs M = y :: (I ++ [xl]) := by rw [hMr, ← hsplit]
    rcases count_D z M y xl I hM' hIne c with h | ⟨a, b, hab, h⟩
    · rw [h]; simp
    refine le_trans (Nat.mul_le_mul_left t h) ?_
    obtain ⟨p, hT, hp⟩ := lemmaT (z - 1) ![y, a, b, xl]
    have hms : ∀ R ∈ msD z, Tm.small (z - 1) R := by
      intro R hR; obtain ⟨fg, hfg, rfl⟩ := List.mem_map.mp hR
      exact small_rD z _ _ (mem_pairs hfg).1 (mem_pairs hfg).2
    rw [cntM_equiv hT c (ctxOf_small z L (K - R) _ P Q hP hQ (by omega)) _ hms, cntM_D]
    have hp12 : p 1 ≤ p 2 := by
      have := (hT.2.2 1 2 0 (by omega)).mp (by simpa using hab); simpa using this
    rw [if_pos hp12]
    have hb0 := hp 0; have hb1 := hp 1; have hb2 := hp 2; have hb3 := hp 3
    have hL : cntL z c p ≤ ML z (p 1) := by
      rw [cntL_red]
      apply le_foldr_max
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨(c.1, c.2.1), ?_, p 0, by simp [bD]; omega, rfl⟩
      exact (ctxs2_mem z c hmem).1
    have hR : cntR z c p ≤ MR z (p 2) := by
      rw [cntR_red]
      apply le_foldr_max
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨c.2.2.2, ?_, p 3, by simp [bD]; omega, rfl⟩
      exact (ctxs2_mem z c hmem).2
    calc t * (cntL z c p * cntR z c p) ≤ t * (ML z (p 1) * MR z (p 2)) :=
          Nat.mul_le_mul_left t (Nat.mul_le_mul hL hR)
      _ ≤ _ := chkD_spec z t hD (p 1) (p 2) (by simp [bD]; omega) (by simp [bD]; omega) hp12

theorem good (z t K0 K : ℕ) (exc : Bool) (hz : 3 ≤ z) (hdiv : t ∣ (wordsOf (z - 1)).length) (hK : K0 ≤ K)
    (hexc : exc = true → 2 ≤ K) (h1 : chk1 z t K0 = true) (h0 : chkC0 z t exc = true) (hC1 : chkC1 z t = true)
    (hD : chkD z t = true) : Good z K t := by
  intro x hxW
  obtain ⟨hw, hws⟩ := (mem_wordsOf _ x).mp hxW
  have key : (∃ gs xs tl, IsAsm z K x gs xs tl) ∧ t * nOrd (cell z K x) ≤ (cell z K x).length := by
    rcases shape_of z K (by omega) x hw hws with ⟨L, P, f, Q, hx, hP, hf, hfs, hQ, hLK, hpc⟩ |
      ⟨L, R, P, f, M, g, Q, hx, hP, hf, hfs, hg, hgs, hQ, hM, hMs, hLR, hRK, hpc⟩
    · exact one_good z t K0 K hz hK h1 x L P f Q hx hP hf hfs hQ hLK hpc
    · exact two_good z t K exc hz hexc h0 hC1 hD x L R P f M g Q hx hP hf hfs hg hgs hQ hM hMs hLR hRK hpc
  obtain ⟨⟨gs, xs, tl, hd⟩, hb⟩ := key
  obtain ⟨hs, hdv⟩ := struct_of z K t (by omega) hdiv x hxW gs xs tl hd
  exact ⟨hs, hdv, hb⟩

end Crank.CA
