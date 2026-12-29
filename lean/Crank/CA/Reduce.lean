import Crank.CA.Two
/-!
Riduzione al riquadro (Lemma T del preprint §4.4, `Crank.lemmaT`) e certificati finiti del Teorema CA, parte 1.
-/
namespace Crank.CA
open Crank

theorem cntM_equiv {d A : ℕ} {p q : Fin d → ℕ} (h : TEquiv A p q) (x : Bool × Option ℕ × Bool × Option ℕ)
    (hx : ctxSmall A x) (ms : List (List (Tm d))) (hms : ∀ R ∈ ms, Tm.small A R) : cntM ms x p = cntM ms x q := by
  unfold cntM
  rw [List.filter_map, List.filter_map, List.length_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro R hR
  simp only [Function.comp_apply]
  exact mokB_equiv h x hx R (hms R hR)

theorem runs_small (z : ℕ) (f : List ℕ) (hf : f ∈ wordsOf (z - 1)) : ∀ v ∈ runs f, v ≤ z - 1 := by
  obtain ⟨hw, hs⟩ := (mem_wordsOf _ f).mp hf
  intro v hv; have := runs_le_sum f hw v hv; omega

theorem getLastD_le (l : List ℕ) (B : ℕ) (h : ∀ v ∈ l, v ≤ B) : l.getLastD 0 ≤ B := by
  rcases l.eq_nil_or_concat with rfl | ⟨L, b, rfl⟩
  · simp
  · simp only [List.concat_eq_append, List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_singleton]
    simp only [Option.some_or, Option.getD_some]; exact h b (by simp)

theorem headD_le (l : List ℕ) (B : ℕ) (h : ∀ v ∈ l, v ≤ B) : l.headD 0 ≤ B := by
  rcases l with _ | ⟨b, l⟩
  · simp
  · exact h b (by simp)

theorem small_var {d A : ℕ} (i : Fin d) (c : ℕ) (h : c ≤ A) : Tm.small A [var i c] := by
  intro t ht; simp at ht; subst ht; exact h

theorem small_rC0 (z : ℕ) (f g : List ℕ) (hf : f ∈ wordsOf (z - 1)) (hg : g ∈ wordsOf (z - 1)) :
    Tm.small (2 * (z - 1)) (rC0 f g) := by
  have h1 := runs_small z f hf; have h2 := runs_small z g hg
  refine small_append (small_append (small_cst _ ?_) (small_var _ _ ?_)) (small_cst _ ?_)
  · intro a ha; have := h1 a (List.dropLast_subset _ ha); omega
  · have := getLastD_le _ _ h1; have := headD_le _ _ h2; omega
  · intro a ha; have := h2 a (List.mem_of_mem_tail ha); omega

theorem small_rC1 (z : ℕ) (f g : List ℕ) (hf : f ∈ wordsOf (z - 1)) (hg : g ∈ wordsOf (z - 1)) :
    Tm.small (z - 1) (rC1 f g) := by
  have h1 := runs_small z f hf; have h2 := runs_small z g hg
  refine small_append (small_append (small_cst _ fun a ha => h1 a (List.dropLast_subset _ ha)) ?_)
    (small_cst _ fun a ha => h2 a (List.mem_of_mem_tail ha))
  intro t ht; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact getLastD_le _ _ h1
  · exact headD_le _ _ h2

theorem small_rD (z : ℕ) (f g : List ℕ) (hf : f ∈ wordsOf (z - 1)) (hg : g ∈ wordsOf (z - 1)) :
    Tm.small (z - 1) (rD f g) := by
  have h1 := runs_small z f hf; have h2 := runs_small z g hg
  refine small_append (small_append (small_cst _ fun a ha => h1 a (List.dropLast_subset _ ha)) ?_)
    (small_cst _ fun a ha => h2 a (List.mem_of_mem_tail ha))
  intro t ht; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact getLastD_le _ _ h1
  · show 0 ≤ z - 1; omega
  · show 0 ≤ z - 1; omega
  · exact headD_le _ _ h2

theorem mem_pairs {z : ℕ} {fg : List ℕ × List ℕ} (h : fg ∈ pairs z) :
    fg.1 ∈ wordsOf (z - 1) ∧ fg.2 ∈ wordsOf (z - 1) := by
  simp only [pairs, List.mem_flatMap, List.mem_map] at h
  obtain ⟨f, hf, g, hg, rfl⟩ := h
  exact ⟨hf, hg⟩

/-! ### C1 col conteggio potato -/

def LfC1 (y : ℕ) (f : List ℕ) : List ℕ := (runs f).dropLast ++ [(runs f).getLastD 0 + y]
def RgC1 (u : ℕ) (g : List ℕ) : List ℕ := [u + (runs g).headD 0] ++ (runs g).tail

theorem evR_rC1 (y u : ℕ) (f g : List ℕ) : evR ![y, u] (rC1 f g) = LfC1 y f ++ RgC1 u g := by
  simp [rC1, evR, Tm.ev, var, cst, LfC1, RgC1, Function.comp_def, Nat.add_comm]

def cntC1 (z : ℕ) (x : Bool × Option ℕ × Bool × Option ℕ) (y u : ℕ) : ℕ :=
  if x.1 then cntC none [(wordsOf (z - 1)).map (fun f => (LfC1 y f).tail), (wordsOf (z - 1)).map (RgC1 u)] x.2.2.2
  else cntC x.2.1 [(wordsOf (z - 1)).map (LfC1 y), (wordsOf (z - 1)).map (RgC1 u)] x.2.2.2

theorem choices_one {α : Type} (B : List α) : choices [B] = B.map (fun b => [b]) := by
  show B.flatMap (fun a => ([[]] : List (List α)).map (a :: ·)) = _
  induction B with
  | nil => rfl
  | cons b B ih => rw [List.flatMap_cons, ih]; rfl

theorem choices_two {α : Type} (A B : List α) :
    choices [A, B] = A.flatMap fun a => B.map fun b => [a, b] := by
  show A.flatMap (fun a => (choices [B]).map (a :: ·)) = _
  rw [choices_one]; congr 1; funext a; rw [List.map_map]; rfl

theorem cntM_C1 (z : ℕ) (x : Bool × Option ℕ × Bool × Option ℕ) (y u : ℕ) :
    cntM (ms1 z) x ![y, u] = cntC1 z x y u := by
  unfold cntM ms1 cntC1 pairs
  rw [List.map_map, List.filter_map, List.length_map]
  split
  · rename_i hx
    rw [← cntC_spec, choices_two, List.flatMap_map, len_filter_flatMap, len_filter_flatMap]
    congr 1; apply List.map_congr_left; intro f _
    simp only [List.filter_map, List.length_map]
    congr 1; apply List.filter_congr; intro g _
    simp only [Function.comp_apply, evR_rC1, mokB, hx, ite_true, List.flatten_cons, List.flatten_nil,
      List.append_nil, Option.toList_none, List.nil_append]
    rw [tail_append_of_ne (by simp [LfC1]), List.append_assoc]
  · rename_i hx
    rw [← cntC_spec, choices_two, List.flatMap_map, len_filter_flatMap, len_filter_flatMap]
    congr 1; apply List.map_congr_left; intro f _
    simp only [List.filter_map, List.length_map]
    congr 1; apply List.filter_congr; intro g _
    simp only [Function.comp_apply, evR_rC1, mokB, hx, Bool.false_eq_true, ite_false, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]

/-! ### D: le due metà dipendono da due parametri ciascuna -/

theorem cntL_red (z : ℕ) (x : Bool × Option ℕ × Bool × Option ℕ) (p : Fin 4 → ℕ) :
    cntL z x p = cntL z x ![p 0, p 1, 0, 0] := by
  unfold cntL; congr 2
  apply List.map_congr_left; intro R hR
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hR
  simp [rDL, evR, Tm.ev, var, cst, Function.comp_def]

theorem cntR_red (z : ℕ) (x : Bool × Option ℕ × Bool × Option ℕ) (p : Fin 4 → ℕ) :
    cntR z x p = cntR z x ![0, 0, p 2, p 3] := by
  unfold cntR; congr 2
  apply List.map_congr_left; intro R hR
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hR
  simp [rDR, evR, Tm.ev, var, cst, Function.comp_def]

theorem cntL_ctx (z : ℕ) (x : Bool × Option ℕ × Bool × Option ℕ) (p : Fin 4 → ℕ) :
    cntL z x p = cntL z (x.1, x.2.1, false, none) p := rfl
theorem cntR_ctx (z : ℕ) (x : Bool × Option ℕ × Bool × Option ℕ) (p : Fin 4 → ℕ) :
    cntR z x p = cntR z (true, none, false, x.2.2.2) p := rfl

theorem le_foldr_max (l : List ℕ) (a : ℕ) (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-! ### I contesti e i certificati -/

/-- Valori di `e` o `q`: assente, oppure `0 … z−2`. -/
def eOpts (z : ℕ) : List (Option ℕ) := none :: (List.range (z - 1)).map some

/-- Contesti a sinistra: `P` vuoto, oppure `P ≠ ∅` con `e`. -/
def ctxLs (z : ℕ) : List (Bool × Option ℕ) := (true, none) :: (eOpts z).map fun e => (false, e)

def ctxs2 (z : ℕ) : List (Bool × Option ℕ × Bool × Option ℕ) :=
  (ctxLs z).flatMap fun pe => (eOpts z).map fun q => (pe.1, pe.2, false, q)

theorem mem_eOpts (z : ℕ) (e : Option ℕ) (h : ∀ v ∈ e, v ≤ z - 2) (hz : 2 ≤ z) : e ∈ eOpts z := by
  rcases e with _ | v
  · simp [eOpts]
  · have := h v rfl; simp [eOpts]; omega

def nF (z : ℕ) : ℕ := (wordsOf (z - 1)).length

/-- C0: `M = 1^c`, `c ≥ 1`; con `exc`, si salta `c = 1` con `P = Q = ∅` (vuol dire `K = 1`). -/
def chkC0 (z t : ℕ) (exc : Bool) : Bool :=
  (ctxs2 z).all fun x => (List.range (2 * (z - 1) + 6)).all fun c =>
    !(decide (1 ≤ c)) || (exc && decide (c = 1) && x.1 && decide (x.2.2.2 = none)) ||
      decide (t * cntM (ms0 z) x ![c] ≤ nF z * nF z)

def chkC1 (z t : ℕ) : Bool :=
  (ctxs2 z).all fun x => (List.range (2 * (z - 1 + 5) + 1)).all fun y => (List.range (2 * (z - 1 + 5) + 1)).all fun u =>
    decide (t * cntC1 z x y u ≤ nF z * nF z)

def bD (z : ℕ) : ℕ := 4 * (z - 1 + 5) + 1

def ML (z u : ℕ) : ℕ := ((ctxLs z).flatMap fun pe => (List.range (bD z)).map fun y =>
  cntL z (pe.1, pe.2, false, none) ![y, u, 0, 0]).foldr max 0
def MR (z v : ℕ) : ℕ := ((eOpts z).flatMap fun q => (List.range (bD z)).map fun x =>
  cntR z (true, none, false, q) ![0, 0, v, x]).foldr max 0

def chkD (z t : ℕ) : Bool :=
  let mls := (List.range (bD z)).map (ML z)
  let mrs := (List.range (bD z)).map (MR z)
  let n2 := nF z * nF z
  (List.range (bD z)).all fun u => (List.range (bD z)).all fun v =>
    !(decide (u ≤ v)) || decide (t * (mls.getD u 0 * mrs.getD v 0) ≤ n2)

theorem chkD_spec (z t : ℕ) (h : chkD z t = true) (u v : ℕ) (hu : u < bD z) (hv : v < bD z) (huv : u ≤ v) :
    t * (ML z u * MR z v) ≤ nF z * nF z := by
  unfold chkD at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  rcases h u hu v hv with h | h
  · exact absurd huv h
  · rwa [List.getD_eq_getElem _ _ (by simpa using hu), List.getD_eq_getElem _ _ (by simpa using hv),
      List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range] at h

/-- Celle a un blocco: `gf` = c'è `g_L`, `pe` = `Pre = ∅`, `c` segmenti a destra; per `K ≥ K0`. -/
def allowed (K0 : ℕ) (gf pe : Bool) (c : ℕ) : Bool :=
  (gf || pe) && (if !gf then decide (min K0 2 ≤ c) else if pe then decide (min (K0 - 1) 2 ≤ c) else true)

def chk1 (z t K0 : ℕ) : Bool :=
  [false, true].all fun gf => [false, true].all fun pe => (List.range 3).all fun c =>
    !(allowed K0 gf pe c) || ((if pe then [none] else eOpts z).all fun e =>
      (if c = 2 then eOpts z else [none]).all fun q =>
        decide (t * cnt1 pe e q (ss1 z gf c) ≤ ((ss1 z gf c).map fun s => (wordsOf s).length).prod))

end Crank.CA
