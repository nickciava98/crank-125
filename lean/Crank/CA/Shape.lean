import Crank.CA.Subst
import Crank.Struct
/-!
Lemmi P e Q per periodo `z` qualunque (ramo C §11: «le prove del preprint §4.1–4.2 valgono parola per parola con
5 → z»), `F(w) ≠ ∅` e le due forme di una parola di `W_{zK+z−1}`.
-/
namespace Crank.CA
open Crank

def IsUnit (z : ℕ) (u : List ℕ) : Prop := ∃ g, u = g ++ [2] ∧ IsWord g ∧ g.sum = z - 2
def IsPreZ (z L : ℕ) (P : List ℕ) : Prop :=
  ∃ l : List (List ℕ), l.length = L ∧ (∀ u ∈ l, IsUnit z u) ∧ P = l.flatten
def IsRUnit (z : ℕ) (u : List ℕ) : Prop := ∃ h, u = 2 :: h ∧ IsWord h ∧ h.sum = z - 2
def IsSufZ (z m : ℕ) (Q : List ℕ) : Prop :=
  ∃ l : List (List ℕ), l.length = m ∧ (∀ u ∈ l, IsRUnit z u) ∧ Q = l.flatten

theorem mem_freeZ (z K : ℕ) (w : List ℕ) (j : ℕ) :
    j ∈ free z K w ↔ j ≤ K ∧ isCut (z * j) w ∧ isCut (z * j + (z - 1)) w := by
  simp only [free, List.mem_filter, List.mem_range, decide_eq_true_eq, mem_cuts]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by omega, b, c⟩

theorem free_pairwiseZ (z K : ℕ) (w : List ℕ) : (free z K w).Pairwise (· < ·) :=
  List.Pairwise.filter _ (List.pairwise_lt_range)

theorem mul_succ' (z j : ℕ) : z * (j + 1) = z * j + z := by ring

theorem mul_le_of_lt (z a b : ℕ) (h : a < b) : z * a + z ≤ z * b := by
  have := Nat.mul_le_mul_left z (show a + 1 ≤ b by omega); rw [mul_succ'] at this; exact this

theorem first_unitZ (z : ℕ) (hz : 2 ≤ z) (P : List ℕ) (hw : IsWord P) (hs : z ≤ P.sum)
    (h : ¬ isCut (z - 1) P) : ∃ g P', P = g ++ [2] ++ P' ∧ IsWord g ∧ g.sum = z - 2 := by
  rcases cut_or_succ P hw (z - 2) (by omega) with h2 | h2
  · obtain ⟨g, rest, e, hg, _⟩ := split_at_cut P (z - 2) h2
    have hgw : IsWord g := (isWord_append.mp (e ▸ hw)).1
    have hrw : IsWord rest := (isWord_append.mp (e ▸ hw)).2
    rcases rest with _ | ⟨x, P'⟩
    · rw [e] at hs; simp at hs; omega
    · rcases isWord_cons.mp hrw with ⟨hx | hx, _⟩
      · exfalso; apply h
        rw [e, isCut_suf _ _ _ (by omega), hg, hx, show z - 1 - (z - 2) = 1 by omega]
        exact Or.inr ⟨le_rfl, isCut_zero _⟩
      · exact ⟨g, P', by rw [e, hx]; simp, hgw, hg⟩
  · exact absurd (by rwa [show z - 2 + 1 = z - 1 by omega] at h2) h

/-- **Lemma P** per periodo `z`. -/
theorem lemmaPZ (z : ℕ) (hz : 2 ≤ z) : ∀ (L : ℕ) (P : List ℕ), IsWord P → P.sum = z * L →
    (∀ j < L, ¬ (isCut (z * j) P ∧ isCut (z * j + (z - 1)) P)) → IsPreZ z L P
  | 0, P, hw, hs, _ => by
    refine ⟨[], rfl, by simp, ?_⟩
    rcases P with _ | ⟨x, P⟩
    · rfl
    · have := isWord_pos hw x (by simp); simp at hs; omega
  | L + 1, P, hw, hs, hf => by
    have h1 : ¬ isCut (z - 1) P := fun h => hf 0 (by omega) ⟨by simpa using isCut_zero P, by simpa using h⟩
    have hzL := mul_succ' z L
    obtain ⟨g, P', rfl, hg, hgs⟩ := first_unitZ z hz P hw (by rw [hs, hzL]; omega) h1
    have hw' : IsWord P' := (isWord_append.mp hw).2
    have hsum : (g ++ [2]).sum = z := by simp [hgs]; omega
    have hs' : P'.sum = z * L := by
      have : (g ++ [2] ++ P').sum = (g ++ [2]).sum + P'.sum := List.sum_append
      omega
    have hf' : ∀ j < L, ¬ (isCut (z * j) P' ∧ isCut (z * j + (z - 1)) P') := by
      intro j hj ⟨c1, c2⟩
      have hzj := mul_succ' z j
      apply hf (j + 1) (by omega)
      constructor
      · rw [isCut_suf _ _ _ (by rw [hsum, hzj]; omega), hsum, show z * (j + 1) - z = z * j by omega]; exact c1
      · rw [isCut_suf _ _ _ (by rw [hsum, hzj]; omega), hsum,
          show z * (j + 1) + (z - 1) - z = z * j + (z - 1) by omega]; exact c2
    obtain ⟨l, hl, hlu, rfl⟩ := lemmaPZ z hz L P' hw' hs' hf'
    exact ⟨(g ++ [2]) :: l, by simp [hl], by
      intro u hu; rcases List.mem_cons.mp hu with rfl | hu; exacts [⟨g, rfl, hg, hgs⟩, hlu u hu], by simp⟩

theorem isWord_reverse' {w : List ℕ} : IsWord w.reverse ↔ IsWord w := by simp [IsWord]

/-- **Lemma Q** per periodo `z`, nella forma `Q = 2 h₁ 2 h₂ ⋯ 2 h_m`. -/
theorem lemmaQZ (z : ℕ) (hz : 2 ≤ z) (m : ℕ) (Q : List ℕ) (hw : IsWord Q) (hs : Q.sum = z * m)
    (hf : ∀ i, 1 ≤ i → i ≤ m → ¬ (isCut (z * i - (z - 1)) Q ∧ isCut (z * i) Q)) : IsSufZ z m Q := by
  have hP : IsPreZ z m Q.reverse := by
    apply lemmaPZ z hz m Q.reverse (isWord_reverse'.mpr hw) (by simp [hs])
    intro j hj ⟨h1, h2⟩
    have hmj : z * m = z * j + z * (m - j) := by rw [← Nat.mul_add]; congr 1; omega
    have hge : z ≤ z * (m - j) := by have := Nat.mul_le_mul_left z (show 1 ≤ m - j by omega); simpa using this
    rw [isCut_reverse _ _ (by rw [hs]; omega), hs] at h1 h2
    apply hf (m - j) (by omega) (by omega)
    constructor
    · rw [show z * (m - j) - (z - 1) = z * m - (z * j + (z - 1)) by omega]; exact h2
    · rw [show z * (m - j) = z * m - z * j by omega]; exact h1
  obtain ⟨l, hl, hu, he⟩ := hP
  refine ⟨(l.map List.reverse).reverse, by simp [hl], ?_, ?_⟩
  · intro u hu'
    simp only [List.mem_reverse, List.mem_map] at hu'
    obtain ⟨v, hv, rfl⟩ := hu'
    obtain ⟨g, rfl, hg, hgs⟩ := hu v hv
    exact ⟨g.reverse, by simp, isWord_reverse'.mpr hg, by simp [hgs]⟩
  · rw [← List.reverse_reverse Q, he, List.reverse_flatten]

/-- `F(w) ≠ ∅`. -/
theorem free_ne_nilZ (z K : ℕ) (hz : 2 ≤ z) (w : List ℕ) (hw : IsWord w) (hs : w.sum = z * K + z - 1) :
    free z K w ≠ [] := by
  classical
  have hend : isCut (z * K + (z - 1)) w := by rw [show z * K + (z - 1) = w.sum by omega]; exact isCut_sum w
  have hex : ∃ j, isCut (z * j + (z - 1)) w := ⟨K, hend⟩
  have hcut : isCut (z * Nat.find hex + (z - 1)) w := Nat.find_spec hex
  have hj0K : Nat.find hex ≤ K := Nat.find_min' hex hend
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · refine List.ne_nil_of_mem ((mem_freeZ z K w 0).mpr ⟨by omega, by simpa using isCut_zero w, ?_⟩)
    rw [h0] at hcut; simpa using hcut
  · set j0 := Nat.find hex with hj0
    have hmin : ¬ isCut (z * (j0 - 1) + (z - 1)) w := Nat.find_min hex (by omega)
    have e : z * j0 = z * (j0 - 1) + z := by
      rw [← mul_succ']; congr 1; omega
    have hle := isCut_le w _ hcut
    rcases cut_or_succ w hw (z * (j0 - 1) + (z - 1)) (by omega) with h | h
    · exact absurd h hmin
    · exact List.ne_nil_of_mem ((mem_freeZ z K w j0).mpr
        ⟨hj0K, by rw [show z * j0 = z * (j0 - 1) + (z - 1) + 1 by omega]; exact h, hcut⟩)

theorem pre_ofZ (z K L : ℕ) (hz : 2 ≤ z) (w P B : List ℕ) (hw : IsWord w) (he : w = P ++ B) (hs : P.sum = z * L)
    (hL : ∀ j ∈ free z K w, L ≤ j) (hLK : L ≤ K) : IsPreZ z L P := by
  have hP : IsWord P := (isWord_append.mp (he ▸ hw)).1
  apply lemmaPZ z hz L P hP hs
  intro j hj ⟨h1, h2⟩
  have hb := mul_le_of_lt z j L hj
  have := hL j ((mem_freeZ z K w j).mpr ⟨by omega, by rw [he, isCut_pre _ _ _ (by omega)]; exact h1,
    by rw [he, isCut_pre _ _ _ (by omega)]; exact h2⟩)
  omega

theorem suf_ofZ (z K R : ℕ) (hz : 2 ≤ z) (w A Q : List ℕ) (hw : IsWord w) (he : w = A ++ Q)
    (hs : A.sum = z * R + (z - 1)) (hws : w.sum = z * K + z - 1) (hR : ∀ j ∈ free z K w, j ≤ R) (hRK : R ≤ K) :
    IsSufZ z (K - R) Q := by
  have hQ : IsWord Q := (isWord_append.mp (he ▸ hw)).2
  have hKR : z * K = z * R + z * (K - R) := by rw [← Nat.mul_add]; congr 1; omega
  have hQs : Q.sum = z * (K - R) := by rw [he, List.sum_append] at hws; omega
  apply lemmaQZ z hz (K - R) Q hQ hQs
  intro i hi1 hi2 ⟨h1, h2⟩
  have hRi : z * (R + i) = z * R + z * i := by ring
  have hge : z ≤ z * i := by have := Nat.mul_le_mul_left z hi1; simpa using this
  have := hR (R + i) ((mem_freeZ z K w _).mpr ⟨by omega,
    by rw [he, isCut_suf _ _ _ (by omega), show z * (R + i) - A.sum = z * i - (z - 1) by omega]; exact h1,
    by rw [he, isCut_suf _ _ _ (by omega), show z * (R + i) + (z - 1) - A.sum = z * i by omega]; exact h2⟩)
  omega

/-- Le due forme di una parola. -/
inductive Shape (z K : ℕ) (x : List ℕ) : Prop
  | one (L : ℕ) (P f Q : List ℕ) (hx : x = P ++ f ++ Q) (hP : IsPreZ z L P) (hf : IsWord f) (hfs : f.sum = z - 1)
      (hQ : IsSufZ z (K - L) Q) (hLK : L ≤ K) (hpc : pieces z K x = pieces1 z K L)
  | two (L R : ℕ) (P f M g Q : List ℕ) (hx : x = P ++ f ++ M ++ g ++ Q) (hP : IsPreZ z L P) (hf : IsWord f)
      (hfs : f.sum = z - 1) (hg : IsWord g) (hgs : g.sum = z - 1) (hQ : IsSufZ z (K - R) Q) (hM : IsWord M)
      (hMs : M.sum + (z - 1) = z * (R - L)) (hLR : L < R) (hRK : R ≤ K)
      (hpc : pieces z K x = [(z * L, z - 1), (z * R, z - 1)])

theorem shape_of (z K : ℕ) (hz : 2 ≤ z) (x : List ℕ) (hw : IsWord x) (hws : x.sum = z * K + z - 1) :
    Shape z K x := by
  have hne := free_ne_nilZ z K hz x hw hws
  set L := (free z K x).head hne
  set R := (free z K x).getLast hne
  have hLm : L ∈ free z K x := List.head_mem hne
  have hRm : R ∈ free z K x := List.getLast_mem hne
  have hLh : (free z K x).head? = some L := List.head?_eq_some_head hne
  have hRh : (free z K x).getLast? = some R := List.getLast?_eq_some_getLast hne
  have hL : ∀ j ∈ free z K x, L ≤ j := head_le _ (free_pairwiseZ z K x) L hLh
  have hR : ∀ j ∈ free z K x, j ≤ R := le_last _ (free_pairwiseZ z K x) R hRh
  obtain ⟨hLK, h0, h4⟩ := (mem_freeZ z K x L).mp hLm
  obtain ⟨hRK, h0R, h4R⟩ := (mem_freeZ z K x R).mp hRm
  obtain ⟨P, r1, e1, hP, _⟩ := split_at_cut x (z * L) h0
  have c1 : ∀ c, z * L ≤ c → (isCut c x ↔ isCut (c - z * L) r1) := by
    intro c hc; rw [e1, isCut_suf _ _ _ (by omega), hP]
  have h4' : isCut (z - 1) r1 := by have := (c1 _ (by omega)).mp h4; simpa using this
  obtain ⟨f, r2, e2, hf, _⟩ := split_at_cut r1 (z - 1) h4'
  by_cases hLR : L = R
  · have hx : x = P ++ f ++ r2 := by rw [e1, e2, List.append_assoc]
    have hw' := hx ▸ hw
    simp only [isWord_append] at hw'
    have hpc : pieces z K x = pieces1 z K L := by unfold pieces; rw [hLh, hRh]; simp [hLR]
    exact Shape.one L P f r2 hx (pre_ofZ z K L hz x P (f ++ r2) hw (by rw [hx, List.append_assoc]) hP hL hLK)
      hw'.1.2 hf (suf_ofZ z K L hz x (P ++ f) r2 hw hx (by simp [hP, hf]) hws
        (fun j hj => hLR ▸ hR j hj) hLK) hLK hpc
  · have hlt : L < R := lt_of_le_of_ne (hL R hRm) hLR
    have hb := mul_le_of_lt z L R hlt
    have c2 : ∀ c, z * L + (z - 1) ≤ c → (isCut c x ↔ isCut (c - (z * L + (z - 1))) r2) := by
      intro c hc; rw [c1 c (by omega), e2, isCut_suf _ _ _ (by omega), hf]
      rw [show c - z * L - (z - 1) = c - (z * L + (z - 1)) by omega]
    have h0R' : isCut (z * R - (z * L + (z - 1))) r2 := (c2 _ (by omega)).mp h0R
    obtain ⟨M, r3, e3, hM, _⟩ := split_at_cut r2 _ h0R'
    have c3 : ∀ c, z * R ≤ c → (isCut c x ↔ isCut (c - z * R) r3) := by
      intro c hc; rw [c2 c (by omega), e3, isCut_suf _ _ _ (by omega), hM]
      rw [show c - (z * L + (z - 1)) - (z * R - (z * L + (z - 1))) = c - z * R by omega]
    have h4R' : isCut (z - 1) r3 := by have := (c3 _ (by omega)).mp h4R; simpa using this
    obtain ⟨g, Q, e4, hg, _⟩ := split_at_cut r3 (z - 1) h4R'
    have hx : x = P ++ f ++ M ++ g ++ Q := by rw [e1, e2, e3, e4]; simp
    have hw' := hx ▸ hw
    simp only [isWord_append] at hw'
    have hRL : z * (R - L) = z * R - z * L := Nat.mul_sub z R L
    have hpc : pieces z K x = [(z * L, z - 1), (z * R, z - 1)] := by
      unfold pieces; rw [hLh, hRh]; simp [hLR]
    refine Shape.two L R P f M g Q hx (pre_ofZ z K L hz x P (f ++ M ++ g ++ Q) hw (by rw [hx]; simp) hP hL hLK)
      hw'.1.1.1.2 hf hw'.1.2 hg ?_ hw'.1.1.2 (by omega) hlt hRK hpc
    exact suf_ofZ z K R hz x (P ++ f ++ M ++ g) Q hw hx (by simp [hP, hf, hM, hg]; omega) hws hR hRK

end Crank.CA
