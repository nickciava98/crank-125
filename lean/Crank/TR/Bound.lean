import Crank.CA.Good
import Crank.TR.Abstract
/-!
**Lemma O** (ramo T §3): nelle celle di CA di periodo `z` qualunque, una cella a un blocco ha al più
`O(z−1)·F(z−1)^s` ordinate (il riempimento del blocco di un'ordinata è ordinato) e una a due blocchi al più
`H(z−1)·O(z−1)` (il primo riempimento è quasi ordinato, il secondo ordinato). Quindi, se `T ∣ F(z)`,
`T·O(z−1) ≤ F(z)` e `T·H(z−1)·O(z−1) ≤ F(z)²`, ogni cella ha al più `|C|/T` ordinate, per ogni `K`.
-/
namespace Crank.TR
open Crank Crank.CA

/-- Parola quasi ordinata: le code non decrescono, tranne forse l'ultima. -/
def almost (f : List ℕ) : Bool := nondecr (runs f).tail.dropLast

/-- `O(N)`: parole ordinate di somma `N` (`= p(N)`). -/
def Oc (N : ℕ) : ℕ := ((wordsOf N).filter ordered).length

/-- `H(N)`: parole quasi ordinate di somma `N`. -/
def Hc (N : ℕ) : ℕ := ((wordsOf N).filter almost).length

theorem nondecr_infix (A B C : List ℕ) (h : nondecr (A ++ B ++ C) = true) : nondecr B = true := by
  rw [nondecr_iff] at *
  exact (List.isChain_append.mp (List.isChain_append.mp h).1).2.1

theorem nondecr_tail (B : List ℕ) (h : nondecr B = true) : nondecr B.tail = true := by
  rcases B with _ | ⟨b, B⟩
  · rfl
  · have := nondecr_infix [b] B [] (by simpa using h)
    simpa using this

theorem mok_infix (Pe : Bool) (e q : Option ℕ) (P1 B S : List ℕ) (h : mokB Pe e q (P1 ++ B ++ S) = true) :
    nondecr B.tail = true := by
  unfold mokB at h
  cases Pe
  · simp only [Bool.false_eq_true, ite_false] at h
    exact nondecr_tail B (nondecr_infix (e.toList ++ P1) B (S ++ q.toList) (by simpa [List.append_assoc] using h))
  · simp only [ite_true] at h
    rcases P1 with _ | ⟨a, P1⟩
    · rcases B with _ | ⟨b, B⟩
      · rfl
      · exact nondecr_infix [] B (S ++ q.toList) (by simpa [List.append_assoc] using h)
    · exact nondecr_tail B (nondecr_infix P1 B (S ++ q.toList) (by simpa [List.append_assoc] using h))

theorem glue_split : ∀ u v : List ℕ, u ≠ [] → v ≠ [] → ∃ c, glue u v = u.dropLast ++ c :: v.tail
  | [], _, h, _ => absurd rfl h
  | [a], [], _, h => absurd rfl h
  | [a], b :: v, _, _ => ⟨a + b, rfl⟩
  | a :: b :: u, v, _, hv => by
    obtain ⟨c, hc⟩ := glue_split (b :: u) v (by simp) hv
    exact ⟨c, by simp [glue, hc]⟩

theorem dropLast_tail (l : List ℕ) : l.dropLast.tail = l.tail.dropLast := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp

/-- In una cella a due blocchi, un membro ordinato ha il primo riempimento quasi ordinato e il secondo ordinato. -/
theorem two_imp (Pe : Bool) (e q : Option ℕ) (f M g : List ℕ) (h : mokB Pe e q (runs (f ++ M ++ g)) = true) :
    almost f = true ∧ ordered g = true := by
  have hf := runs_ne_nil f
  have hM := runs_ne_nil M
  have hg := runs_ne_nil g
  obtain ⟨c, hc⟩ := glue_split (runs f) (runs M) hf hM
  have hG : glue (runs f) (runs M) ≠ [] := by rw [hc]; simp
  obtain ⟨c', hc'⟩ := glue_split (glue (runs f) (runs M)) (runs g) hG hg
  have hr : runs (f ++ M ++ g) = (glue (runs f) (runs M)).dropLast ++ c' :: (runs g).tail := by
    rw [runs_append, runs_append, hc']
  constructor
  · have e1 : (glue (runs f) (runs M)).dropLast = (runs f).dropLast ++ (c :: (runs M).tail).dropLast := by
      rw [hc, List.dropLast_append_of_ne_nil (by simp)]
    rw [hr, e1, List.append_assoc] at h
    have := mok_infix Pe e q [] (runs f).dropLast ((c :: (runs M).tail).dropLast ++ c' :: (runs g).tail)
      (by simpa using h)
    unfold almost; rw [← dropLast_tail]; exact this
  · rw [hr] at h
    have := mok_infix Pe e q (glue (runs f) (runs M)).dropLast (c' :: (runs g).tail) [] (by simpa using h)
    rw [ordered_runs]; simpa using this

theorem choices_cons {α : Type} (A : List α) (As : List (List α)) :
    choices (A :: As) = A.flatMap fun a => (choices As).map (a :: ·) := rfl

theorem sum_map_const' {α : Type} (k : ℕ) : ∀ A : List α, (A.map fun _ => k).sum = A.length * k
  | [] => by simp
  | _ :: A => by simp [sum_map_const' k A]; ring

theorem choices_length {α : Type} : ∀ As : List (List α), (choices As).length = (As.map List.length).prod
  | [] => rfl
  | A :: As => by
    rw [choices_cons, List.length_flatMap]
    simp only [List.length_map, choices_length As, List.map_cons, List.prod_cons]
    rw [sum_map_const']

theorem choices_len_mem {α : Type} : ∀ (As : List (List α)) (c : List α), c ∈ choices As → c.length = As.length
  | [], c, h => by simp [choices] at h; simp [h]
  | A :: As, c, h => by
    rw [choices_cons] at h
    obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h
    simp [choices_len_mem As c' hc']

/-- Il predicato sul primo componente. -/
def atHead {α : Type} (P : α → Bool) : List α → Bool
  | a :: _ => P a
  | [] => false

/-- Il predicato sul secondo componente. -/
def atSnd {α : Type} (P : α → Bool) : List α → Bool
  | _ :: a :: _ => P a
  | _ => false

theorem len_head {α : Type} (P : α → Bool) (Rs : List (List α)) :
    ∀ A : List α, ((choices (A :: Rs)).filter (atHead P)).length = (A.filter P).length * (choices Rs).length
  | [] => by simp [choices]
  | a :: A => by
    have ih := len_head P Rs A
    simp only [choices, List.flatMap_cons, List.filter_append, List.length_append] at ih ⊢
    rw [ih]
    have : ((choices Rs).map (a :: ·)).filter (atHead P) = if P a then (choices Rs).map (a :: ·) else [] := by
      split_ifs with hp
      · apply List.filter_eq_self.mpr; intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp [atHead, hp]
      · apply List.filter_eq_nil_iff.mpr; intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp [atHead, hp]
    rw [this]
    by_cases hp : P a <;> simp [hp, List.filter_cons] <;> ring

theorem len_snd {α : Type} (P : α → Bool) (A0 A : List α) (Rs : List (List α)) :
    ((choices (A0 :: A :: Rs)).filter (atSnd P)).length = A0.length * ((A.filter P).length * (choices Rs).length) := by
  induction A0 with
  | nil => simp [choices]
  | cons a A0 ih =>
    rw [choices_cons] at ih
    rw [choices_cons, List.flatMap_cons, List.filter_append, List.length_append, ih]
    have hcomp : (atSnd P ∘ fun x => a :: x) = atHead P := by
      funext x; cases x <;> rfl
    rw [List.filter_map, hcomp, List.length_map, len_head]
    simp only [List.length_cons]; ring

/-- Una cella a un blocco: `T · cnt1 ≤ |C|`. -/
theorem one_gen (z T : ℕ) (h1 : T * Oc (z - 1) ≤ nF z) (Pe : Bool) (e q : Option ℕ) (gf : Bool) (c : ℕ) :
    T * cnt1 Pe e q (ss1 z gf c) ≤ ((ss1 z gf c).map fun s => (wordsOf s).length).prod := by
  set Rs := (List.replicate c (z - 2)).map wordsOf
  have hR : (choices Rs).length = ((List.replicate c (z - 2)).map fun s => (wordsOf s).length).prod := by
    rw [choices_length]; simp [Rs, Function.comp_def]
  cases gf
  · have hs : ss1 z false c = (z - 1) :: List.replicate c (z - 2) := by simp [ss1]
    rw [hs, ← cnt1_spec, tuples_eq]
    have hle : ((choices (((z - 1) :: List.replicate c (z - 2)).map wordsOf)).filter
        (fun fs => mokB Pe e q (fs.map runs).flatten)).length ≤
        ((choices (wordsOf (z - 1) :: Rs)).filter (atHead ordered)).length := by
      apply filter_len_mono
      intro fs hfs hm
      have hl := choices_len_mem _ fs hfs
      rcases fs with _ | ⟨f, hs'⟩
      · simp at hl
      · simp only [atHead]
        simp only [List.map_cons, List.flatten_cons] at hm
        have := mok_infix Pe e q [] (runs f) _ (by simpa using hm)
        rw [ordered_runs]; exact this
    rw [len_head, hR] at hle
    simp only [List.map_cons, List.prod_cons]
    calc T * _ ≤ T * (Oc (z - 1) * _) := Nat.mul_le_mul_left T hle
      _ = (T * Oc (z - 1)) * _ := by ring
      _ ≤ nF z * _ := Nat.mul_le_mul_right _ h1
      _ = _ := rfl
  · have hs : ss1 z true c = (z - 2) :: (z - 1) :: List.replicate c (z - 2) := by simp [ss1]
    rw [hs, ← cnt1_spec, tuples_eq]
    have hle : ((choices (((z - 2) :: (z - 1) :: List.replicate c (z - 2)).map wordsOf)).filter
        (fun fs => mokB Pe e q (fs.map runs).flatten)).length ≤
        ((choices (wordsOf (z - 2) :: wordsOf (z - 1) :: Rs)).filter (atSnd ordered)).length := by
      apply filter_len_mono
      intro fs hfs hm
      have hl := choices_len_mem _ fs hfs
      rcases fs with _ | ⟨g, _ | ⟨f, hs'⟩⟩
      · simp at hl
      · simp at hl
      · simp only [atSnd]
        simp only [List.map_cons, List.flatten_cons] at hm
        have := mok_infix Pe e q (runs g) (runs f) _ (by simpa [List.append_assoc] using hm)
        rw [ordered_runs]; exact this
    rw [len_snd, hR] at hle
    simp only [List.map_cons, List.prod_cons]
    calc T * _ ≤ T * (_ * (Oc (z - 1) * _)) := Nat.mul_le_mul_left T hle
      _ = _ * ((T * Oc (z - 1)) * _) := by ring
      _ ≤ _ * (nF z * _) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
      _ = _ := rfl

/-- **Lemma O**, forma formale: con `T ∣ F(z)`, `T·O(z−1) ≤ F(z)` e `T·H(z−1)·O(z−1) ≤ F(z)²` le celle di
periodo `z` sono una partizione di `W_{zK+z−1}` con al più `|C|/T` ordinate, per ogni `K`. -/
theorem good_gen (z T K : ℕ) (hz : 3 ≤ z) (hdiv : T ∣ nF z) (h1 : T * Oc (z - 1) ≤ nF z)
    (h2 : T * (Hc (z - 1) * Oc (z - 1)) ≤ nF z * nF z) : Crank.CA.Good z K T := by
  intro x hxW
  obtain ⟨hw, hws⟩ := (mem_wordsOf _ x).mp hxW
  have key : (∃ gs xs tl, IsAsm z K x gs xs tl) ∧ T * Crank.CA.nOrd (Crank.CA.cell z K x) ≤ (Crank.CA.cell z K x).length := by
    rcases Crank.CA.shape_of z K (by omega) x hw hws with ⟨L, P, f, Q, hx, hP, hf, hfs, hQ, hLK, hpc⟩ |
      ⟨L, R, P, f, M, g, Q, hx, hP, hf, hfs, hg, hgs, hQ, hM, hMs, hLR, hRK, hpc⟩
    · obtain ⟨hd, hlen, e, q, hb, -⟩ := Crank.CA.one_bound z K L hz x P f Q hx hP hf hfs hQ hLK hpc
      exact ⟨hd, by rw [hlen]; exact le_trans (Nat.mul_le_mul_left T hb) (one_gen z T h1 _ e q _ _)⟩
    · obtain ⟨hd, hlen, hb⟩ := Crank.CA.two_bound z K L R hz x P f M g Q hx hP hf hfs hg hgs hQ hM hMs hLR hpc
      refine ⟨hd, ?_⟩
      rw [hlen]
      have hle : ((Crank.CA.pairs z).filter (fun fg => mokB P.isEmpty (rhoP P).tail.getLast? (rhoQ Q).head?
          (runs (fg.1 ++ M ++ fg.2)))).length ≤
          ((Crank.CA.pairs z).filter (fun fg => almost fg.1 && true && ordered fg.2)).length := by
        apply filter_len_mono
        intro fg _ hm
        obtain ⟨ha, ho⟩ := two_imp _ _ _ fg.1 M fg.2 hm
        simp [ha, ho]
      rw [Crank.CA.pairs, len_filter_prod] at hle
      simp only [ite_true] at hle
      calc T * Crank.CA.nOrd (Crank.CA.cell z K x) ≤ T * (Hc (z - 1) * Oc (z - 1)) :=
            Nat.mul_le_mul_left T (le_trans hb (by rw [Crank.CA.pairs] at *; exact hle))
        _ ≤ _ := h2
  obtain ⟨⟨gs, xs, tl, hd⟩, hb⟩ := key
  obtain ⟨hs, hdv⟩ := Crank.CA.struct_of z K T (by omega) hdiv x hxW gs xs tl hd
  exact ⟨hs, hdv, hb⟩

end Crank.TR
