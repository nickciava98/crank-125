import Crank.CA.Bound
/-!
Celle a due blocchi (ramo C §11, punto 3 della prova di 1): `P · f M g · Q`. Le ordinate sono al più quelle del
modello `C0` (`M = 1^c`), `C1` (`M = 1^y 2 1^u`) o `D` (almeno due 2 in `M`), con i termini affini del preprint
§4.3. In `D` il modello si spezza: sinistra × destra, con la condizione `u ≤ x′`.
-/
namespace Crank.CA
open Crank

/-- Le coppie di riempimenti dei due blocchi. -/
def pairs (z : ℕ) : List (List ℕ × List ℕ) := (wordsOf (z - 1)).flatMap fun f => (wordsOf (z - 1)).map fun g => (f, g)

theorem flatMap_single (l : List (List ℕ)) : l.flatMap (fun f => [[f]]) = l.map (fun g => [g]) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih]; rfl

theorem tuples_one (s : ℕ) : tuples [s] = (wordsOf s).map (fun g => [g]) := by
  rw [← flatMap_single]; rfl

theorem tuples_two (s : ℕ) : tuples [s, s] =
    ((wordsOf s).flatMap fun f => (wordsOf s).map fun g => (f, g)).map (fun fg => [fg.1, fg.2]) := by
  rw [show tuples [s, s] = (wordsOf s).flatMap fun f => (tuples [s]).map (f :: ·) from rfl, tuples_one,
    List.map_flatMap]
  congr 1; funext f; simp [List.map_map, Function.comp_def]

/-- Cella a due blocchi: struttura e limite delle ordinate. -/
theorem two_bound (z K L R : ℕ) (hz : 3 ≤ z) (x P f M g Q : List ℕ) (hx : x = P ++ f ++ M ++ g ++ Q)
    (hP : IsPreZ z L P) (hf : IsWord f) (hfs : f.sum = z - 1) (hg : IsWord g) (hgs : g.sum = z - 1)
    (hQ : IsSufZ z (K - R) Q) (hM : IsWord M) (hMs : M.sum + (z - 1) = z * (R - L)) (hLR : L < R)
    (hpc : pieces z K x = [(z * L, z - 1), (z * R, z - 1)]) :
    (∃ gs xs tl, IsAsm z K x gs xs tl) ∧
    (cell z K x).length = (wordsOf (z - 1)).length * (wordsOf (z - 1)).length ∧ nOrd (cell z K x) ≤
      ((pairs z).filter (fun fg => mokB P.isEmpty (rhoP P).tail.getLast? (rhoQ Q).head?
        (runs (fg.1 ++ M ++ fg.2)))).length := by
  subst hx
  obtain ⟨hPw, hPs⟩ := isPreZ_word_sum z L (by omega) P hP
  obtain ⟨hQw, _⟩ := isSufZ_word_sum z (K - R) (by omega) Q hQ
  have hasm : P ++ f ++ M ++ g ++ Q = asm [P, M] [f, g] Q := by simp [asm]
  have hRL : z * R = z * L + z * (R - L) := by rw [← Nat.mul_add]; congr 1; omega
  have hd : IsAsm z K (P ++ f ++ M ++ g ++ Q) [P, M] [f, g] Q := by
    refine ⟨hasm, ?_, ?_, hQw, rfl, ?_, by simp [hfs]⟩
    · intro a ha; simp at ha; rcases ha with rfl | rfl; exacts [hPw, hM]
    · intro a ha; simp at ha; rcases ha with rfl | rfl; exacts [hf, hg]
    · rw [hpc]; simp [posOf, hPs, hfs, hgs]; omega
  have hcw := cw_asm z K [P, M] [f, g] Q (hasm ▸ hd)
  rw [← hasm] at hcw
  refine ⟨⟨_, _, _, hd⟩, ?_, ?_⟩
  · rw [show (cell z K (P ++ f ++ M ++ g ++ Q)).length = (cw z K (P ++ f ++ M ++ g ++ Q)).length by simp [cw], hcw,
      List.length_map, tuples_length]
    simp [hfs, hgs]
  rw [nOrd_eq, show (cell z K (P ++ f ++ M ++ g ++ Q)).map Prod.snd = cw z K (P ++ f ++ M ++ g ++ Q) from rfl, hcw]
  simp only [List.map_cons, List.map_nil, hfs, hgs]
  rw [tuples_two, List.map_map, List.filter_map, List.length_map]
  apply filter_len_mono
  intro fg _ ho
  simp only [Function.comp_apply, asm] at ho
  have e : P ++ fg.1 ++ (M ++ fg.2 ++ Q) = P ++ (fg.1 ++ M ++ fg.2) ++ Q := by simp
  rw [e] at ho
  exact ordered_imp_mokB P _ Q (ctx_of z L (K - R) P Q hP hQ) ho

def ms0 (z : ℕ) : List (List (Tm 1)) := (pairs z).map fun fg => rC0 fg.1 fg.2
def ms1 (z : ℕ) : List (List (Tm 2)) := (pairs z).map fun fg => rC1 fg.1 fg.2
def msD (z : ℕ) : List (List (Tm 4)) := (pairs z).map fun fg => rD fg.1 fg.2

/-- Il conteggio di un modello: membri `ms`, contesto `x = (Pe, e, _, q)`, parametri `p`. -/
def cntM {d : ℕ} (ms : List (List (Tm d))) (x : Bool × Option ℕ × Bool × Option ℕ) (p : Fin d → ℕ) : ℕ :=
  ((ms.map (evR p)).filter (mokB x.1 x.2.1 x.2.2.2)).length

theorem count_C0 (z : ℕ) (M : List ℕ) (c : ℕ) (hM : runs M = [c]) (x : Bool × Option ℕ × Bool × Option ℕ) :
    ((pairs z).filter (fun fg => mokB x.1 x.2.1 x.2.2.2 (runs (fg.1 ++ M ++ fg.2)))).length = cntM (ms0 z) x ![c] := by
  unfold cntM ms0
  rw [List.map_map, List.filter_map, List.length_map]
  congr 1; apply List.filter_congr; intro fg _
  simp only [Function.comp_apply]; rw [runs_C0 _ _ _ _ hM]

theorem count_C1 (z : ℕ) (M : List ℕ) (y u : ℕ) (hM : runs M = [y, u]) (x : Bool × Option ℕ × Bool × Option ℕ) :
    ((pairs z).filter (fun fg => mokB x.1 x.2.1 x.2.2.2 (runs (fg.1 ++ M ++ fg.2)))).length =
      cntM (ms1 z) x ![y, u] := by
  unfold cntM ms1
  rw [List.map_map, List.filter_map, List.length_map]
  congr 1; apply List.filter_congr; intro fg _
  simp only [Function.comp_apply]; rw [runs_C1 _ _ _ _ _ hM]

theorem chain_mid (Pe : Bool) (e q : Option ℕ) (A I B : List ℕ) (hA : A ≠ []) (h : mokB Pe e q (A ++ I ++ B) = true) :
    I.IsChain (· ≤ ·) := by
  unfold mokB at h
  split at h
  · rw [nondecr_iff, List.append_assoc A I B, tail_append_of_ne hA] at h
    have h' : (A.tail ++ I ++ (B ++ q.toList)).IsChain (· ≤ ·) := by simpa [List.append_assoc] using h
    exact (List.isChain_append.mp (List.isChain_append.mp h').1).2.1
  · rw [nondecr_iff] at h
    have h' : (e.toList ++ A ++ I ++ (B ++ q.toList)).IsChain (· ≤ ·) := by simpa [List.append_assoc] using h
    exact (List.isChain_append.mp (List.isChain_append.mp h').1).2.1

theorem count_D (z : ℕ) (M : List ℕ) (y x : ℕ) (I : List ℕ) (hM : runs M = y :: (I ++ [x])) (hI : I ≠ [])
    (c : Bool × Option ℕ × Bool × Option ℕ) :
    ((pairs z).filter (fun fg => mokB c.1 c.2.1 c.2.2.2 (runs (fg.1 ++ M ++ fg.2)))).length = 0 ∨
      ∃ u x', u ≤ x' ∧ ((pairs z).filter (fun fg => mokB c.1 c.2.1 c.2.2.2 (runs (fg.1 ++ M ++ fg.2)))).length ≤
        cntM (msD z) c ![y, u, x', x] := by
  obtain ⟨u, hu⟩ : ∃ u, I.head? = some u := by rcases I with _ | ⟨u, I⟩; exact absurd rfl hI; exact ⟨u, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ v, I.getLast? = some v := ⟨I.getLast hI, List.getLast?_eq_some_getLast hI⟩
  have hA : ∀ f : List ℕ, (runs f).dropLast ++ [(runs f).getLastD 0 + y] ≠ [] := by intro f; simp
  by_cases hc : I.IsChain (· ≤ ·)
  · right
    refine ⟨u, x', chain_le_last I hc u (List.mem_of_head? hu) x' hx', ?_⟩
    unfold cntM msD
    rw [List.map_map, List.filter_map, List.length_map]
    apply filter_len_mono
    intro fg _ h
    simp only [Function.comp_apply, runs_Dmodel]
    rw [runs_Dreal _ _ _ _ _ _ hM, mokB_collapse _ _ _ _ _ _ u x' (hA fg.1) hu hx' hc] at h
    exact h
  · left
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro fg _ h
    rw [runs_Dreal _ _ _ _ _ _ hM] at h
    exact hc (chain_mid _ _ _ _ _ _ (hA fg.1) h)

/-! ### `D`: sinistra × destra -/

def rDL (f : List ℕ) : List (Tm 4) := ((runs f).dropLast.map cst) ++ [var 0 ((runs f).getLastD 0), var 1 0]
def rDR (g : List ℕ) : List (Tm 4) := [var 2 0, var 3 ((runs g).headD 0)] ++ ((runs g).tail.map cst)

theorem nd_pair (X Y : List ℕ) (u v : ℕ) :
    nondecr (X ++ [u, v] ++ Y) = (nondecr (X ++ [u]) && decide (u ≤ v) && nondecr (v :: Y)) := by
  rw [show X ++ [u, v] ++ Y = (X ++ [u]) ++ (v :: Y) by simp, nondecr_append]
  simp [nondecr, Bool.and_assoc]

theorem D_split (Pe : Bool) (e q : Option ℕ) (f g : List ℕ) (p : Fin 4 → ℕ) :
    mokB Pe e q (evR p (rD f g)) =
      (mokB Pe e none (evR p (rDL f)) && decide (p 1 ≤ p 2) && mokB false none q (evR p (rDR g))) := by
  obtain ⟨y, u, x', x, rfl⟩ : ∃ y u x' x, p = ![y, u, x', x] := ⟨p 0, p 1, p 2, p 3, fin4_eq p⟩
  set A := (runs f).dropLast ++ [(runs f).getLastD 0 + y]
  set B := [x + (runs g).headD 0] ++ (runs g).tail
  have hA : A ≠ [] := by simp [A]
  have e0 : evR ![y, u, x', x] (rD f g) = A ++ [u, x'] ++ B := runs_Dmodel f g y u x' x
  have eL : evR ![y, u, x', x] (rDL f) = A ++ [u] := by
    simp [rDL, evR, Tm.ev, var, cst, A, Function.comp_def, Nat.add_comm]
  have eR : evR ![y, u, x', x] (rDR g) = x' :: B := by
    simp [rDR, evR, Tm.ev, var, cst, B, Function.comp_def, Nat.add_comm]
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [e0, eL, eR]
  cases Pe
  · show nondecr (e.toList ++ (A ++ [u, x'] ++ B) ++ q.toList) =
      (nondecr (e.toList ++ (A ++ [u]) ++ []) && decide (u ≤ x') && nondecr ([] ++ (x' :: B) ++ q.toList))
    rw [show e.toList ++ (A ++ [u, x'] ++ B) ++ q.toList = (e.toList ++ A) ++ [u, x'] ++ (B ++ q.toList) by simp,
      nd_pair]
    simp only [List.append_nil, List.append_assoc, List.nil_append, List.cons_append]
  · show nondecr ((A ++ [u, x'] ++ B).tail ++ q.toList) =
      (nondecr ((A ++ [u]).tail ++ []) && decide (u ≤ x') && nondecr ([] ++ (x' :: B) ++ q.toList))
    rw [List.append_assoc A, tail_append_of_ne hA, tail_append_of_ne hA,
      show A.tail ++ ([u, x'] ++ B) ++ q.toList = A.tail ++ [u, x'] ++ (B ++ q.toList) by simp, nd_pair]
    simp only [List.append_nil, List.append_assoc, List.nil_append, List.cons_append]

theorem len_filter_prod {α β : Type} (A : List α) (B : List β) (p : α → Bool) (r : β → Bool) (c : Bool) :
    ((A.flatMap fun a => B.map fun b => (a, b)).filter (fun ab => p ab.1 && c && r ab.2)).length =
      if c then (A.filter p).length * (B.filter r).length else 0 := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih]
    rw [List.filter_map, List.length_map]
    by_cases hc : c = true <;> by_cases hp : p a = true <;> simp [hc, hp, List.filter_cons, Function.comp_def] <;>
      ring

def cntL (z : ℕ) (x : Bool × Option ℕ × Bool × Option ℕ) (p : Fin 4 → ℕ) : ℕ :=
  (((wordsOf (z - 1)).map rDL).map (evR p) |>.filter (mokB x.1 x.2.1 none)).length
def cntR (z : ℕ) (x : Bool × Option ℕ × Bool × Option ℕ) (p : Fin 4 → ℕ) : ℕ :=
  (((wordsOf (z - 1)).map rDR).map (evR p) |>.filter (mokB false none x.2.2.2)).length

theorem cntM_D (z : ℕ) (x : Bool × Option ℕ × Bool × Option ℕ) (p : Fin 4 → ℕ) :
    cntM (msD z) x p = if p 1 ≤ p 2 then cntL z x p * cntR z x p else 0 := by
  unfold cntM msD cntL cntR pairs
  rw [List.map_map, List.filter_map, List.length_map]
  have : (List.filter (mokB x.1 x.2.1 x.2.2.2 ∘ evR p ∘ fun fg => rD fg.1 fg.2)
      ((wordsOf (z - 1)).flatMap fun f => (wordsOf (z - 1)).map fun g => (f, g))) =
      List.filter (fun fg => mokB x.1 x.2.1 none (evR p (rDL fg.1)) && decide (p 1 ≤ p 2) &&
        mokB false none x.2.2.2 (evR p (rDR fg.2)))
      ((wordsOf (z - 1)).flatMap fun f => (wordsOf (z - 1)).map fun g => (f, g)) := by
    apply List.filter_congr; intro fg _; simp only [Function.comp_apply]; exact D_split _ _ _ _ _ _
  rw [this, len_filter_prod (wordsOf (z - 1)) (wordsOf (z - 1)) (fun f => mokB x.1 x.2.1 none (evR p (rDL f)))
    (fun g => mokB false none x.2.2.2 (evR p (rDR g))) (decide (p 1 ≤ p 2))]
  simp only [List.map_map, List.filter_map, List.length_map, decide_eq_true_eq]
  rfl

end Crank.CA
