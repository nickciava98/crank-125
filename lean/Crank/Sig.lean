import Crank.Compress
import Crank.LemmaL
/-!
Il modello astratto di una cella (preprint §4.3-4.5): corse come termini affini nei parametri, contesti finiti.
-/
namespace Crank

/-- Un termine: un parametro (o niente) più una costante. -/
structure Tm (d : ℕ) where
  v : Option (Fin d)
  c : ℕ

def Tm.ev {d : ℕ} (p : Fin d → ℕ) (t : Tm d) : ℕ := (match t.v with | none => 0 | some i => p i) + t.c

def cst {d : ℕ} (c : ℕ) : Tm d := ⟨none, c⟩
def var {d : ℕ} (i : Fin d) (c : ℕ) : Tm d := ⟨some i, c⟩

/-- Ordine del modello, in `Bool`. -/
def mokB (Pe : Bool) (e q : Option ℕ) (r : List ℕ) : Bool :=
  if Pe then nondecr (r.tail ++ q.toList) else nondecr (e.toList ++ r ++ q.toList)

/-- Le corse astratte del membro `(f, g)` di una cella con `d` parametri. -/
def rU (f : List ℕ) : List (Tm 0) := (runs f).map cst
def rC0 (f g : List ℕ) : List (Tm 1) :=
  ((runs f).dropLast.map cst) ++ [var 0 ((runs f).getLastD 0 + (runs g).headD 0)] ++ ((runs g).tail.map cst)
def rC1 (f g : List ℕ) : List (Tm 2) :=
  ((runs f).dropLast.map cst) ++ [var 0 ((runs f).getLastD 0), var 1 ((runs g).headD 0)] ++ ((runs g).tail.map cst)
def rD (f g : List ℕ) : List (Tm 4) :=
  ((runs f).dropLast.map cst) ++ [var 0 ((runs f).getLastD 0), var 1 0, var 2 0, var 3 ((runs g).headD 0)] ++
    ((runs g).tail.map cst)

/-- I valori (mod 5) delle ordinate del modello. -/
def avals (Pe Qe : Bool) (e q : Option ℕ) (rs : List (List ℕ)) : List ℕ :=
  (rs.filter (mokB Pe e q)).map (fun r => ((mval Pe Qe r) % 5).toNat)

def aok (m : ℕ) (vs : List ℕ) : Bool := (List.range 5).all (fun i => decide (vs.count i ≤ m))

def ctxs : List (Bool × Option ℕ × Bool × Option ℕ) :=
  (([(true, none)] ++ [none, some 0, some 1, some 3].map (fun e => (false, e))) : List (Bool × Option ℕ)).flatMap
    fun pe => (([(true, none)] ++ [some 0, some 1, some 3].map (fun q => (false, q))) : List (Bool × Option ℕ)).map
      fun qq => (pe.1, pe.2, qq.1, qq.2)

def evR {d : ℕ} (p : Fin d → ℕ) (R : List (Tm d)) : List ℕ := R.map (Tm.ev p)

/-- Validità del modello con membri `ms`, contesto `x`, parametri `p`. -/
def validM {d : ℕ} (m : ℕ) (ms : List (List (Tm d))) (x : Bool × Option ℕ × Bool × Option ℕ) (p : Fin d → ℕ) :
    Bool :=
  aok m (avals x.1 x.2.2.1 x.2.1 x.2.2.2 (ms.map (evR p)))

def msU : List (List (Tm 0)) := fills.map rU
def msC0 : List (List (Tm 1)) := fills.flatMap fun f => fills.map fun g => rC0 f g
def msC1 : List (List (Tm 2)) := fills.flatMap fun f => fills.map fun g => rC1 f g
def msD : List (List (Tm 4)) := fills.flatMap fun f => fills.map fun g => rD f g

/-! ### Invarianza per l'equivalenza del Lemma T -/

theorem Tm.ev_le_iff {d A : ℕ} {p q : Fin d → ℕ} (h : TEquiv A p q) (t u : Tm d) (ht : t.c ≤ A) (hu : u.c ≤ A) :
    t.ev p ≤ u.ev p ↔ t.ev q ≤ u.ev q := by
  obtain ⟨_, h2, h3⟩ := h
  rcases t with ⟨_ | i, a⟩ <;> rcases u with ⟨_ | j, b⟩ <;> simp only [Tm.ev] at ht hu ⊢
  · have := h2 j (a - b) (by omega); omega
  · have := h2 i (b + 1 - a) (by omega); omega
  · by_cases hab : b ≤ a
    · have := h3 i j (a - b) (by omega); omega
    · have := h3 j i (b + 1 - a) (by omega); omega

theorem Tm.ev_mod {d A : ℕ} {p q : Fin d → ℕ} (h : TEquiv A p q) (t : Tm d) : t.ev p % 5 = t.ev q % 5 := by
  rcases t with ⟨_ | i, a⟩ <;> simp only [Tm.ev]
  · have := h.1 i; omega

def Tm.small {d : ℕ} (A : ℕ) (l : List (Tm d)) : Prop := ∀ t ∈ l, t.c ≤ A

theorem nondecr_map_equiv {d A : ℕ} {p q : Fin d → ℕ} (h : TEquiv A p q) :
    ∀ l : List (Tm d), Tm.small A l → nondecr (l.map (Tm.ev p)) = nondecr (l.map (Tm.ev q))
  | [], _ => rfl
  | [_], _ => rfl
  | t :: u :: l, hs => by
    simp only [List.map_cons, nondecr]
    have ih := nondecr_map_equiv h (u :: l) (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons] at ih
    rw [ih]
    congr 1
    exact decide_eq_decide.mpr
      (Tm.ev_le_iff h t u (hs t (by simp)) (hs u (by simp)))

@[simp] theorem ev_cst {d : ℕ} (p : Fin d → ℕ) (c : ℕ) : (cst c : Tm d).ev p = c := by simp [Tm.ev, cst]

theorem map_cst_ev {d : ℕ} (p : Fin d → ℕ) (l : List ℕ) : (l.map (cst (d := d))).map (Tm.ev p) = l := by
  simp [List.map_map, Function.comp_def]

def ctxSmall (A : ℕ) (x : Bool × Option ℕ × Bool × Option ℕ) : Prop := (∀ a ∈ x.2.1, a ≤ A) ∧ ∀ a ∈ x.2.2.2, a ≤ A

theorem small_append {d A : ℕ} {l l' : List (Tm d)} (h : Tm.small A l) (h' : Tm.small A l') :
    Tm.small A (l ++ l') := by
  intro t ht; rcases List.mem_append.mp ht with ht | ht; exacts [h t ht, h' t ht]

theorem small_cst {d A : ℕ} (l : List ℕ) (h : ∀ a ∈ l, a ≤ A) : Tm.small A (l.map (cst (d := d))) := by
  intro t ht; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht; exact h a ha

theorem small_tail {d A : ℕ} {l : List (Tm d)} (h : Tm.small A l) : Tm.small A l.tail :=
  fun t ht => h t (List.mem_of_mem_tail ht)

theorem mokB_equiv {d A : ℕ} {p q : Fin d → ℕ} (h : TEquiv A p q) (x : Bool × Option ℕ × Bool × Option ℕ)
    (hx : ctxSmall A x) (R : List (Tm d)) (hR : Tm.small A R) :
    mokB x.1 x.2.1 x.2.2.2 (evR p R) = mokB x.1 x.2.1 x.2.2.2 (evR q R) := by
  unfold mokB evR
  split
  · have e1 : ∀ p' : Fin d → ℕ, (R.map (Tm.ev p')).tail ++ x.2.2.2.toList =
        (R.tail ++ x.2.2.2.toList.map cst).map (Tm.ev p') := by
      intro p'; rw [List.map_append, map_cst_ev, List.map_tail]
    rw [e1 p, e1 q]
    exact nondecr_map_equiv h _ (small_append (small_tail hR) (small_cst _ (by simpa using hx.2)))
  · have e1 : ∀ p' : Fin d → ℕ, x.2.1.toList ++ R.map (Tm.ev p') ++ x.2.2.2.toList =
        (x.2.1.toList.map cst ++ R ++ x.2.2.2.toList.map cst).map (Tm.ev p') := by
      intro p'; rw [List.map_append, List.map_append, map_cst_ev, map_cst_ev]
    rw [e1 p, e1 q]
    exact nondecr_map_equiv h _ (small_append (small_append (small_cst _ (by simpa using hx.1)) hR)
      (small_cst _ (by simpa using hx.2)))

theorem natCast_emod_eq {a b : ℕ} (h : a % 5 = b % 5) : (a : ℤ) % 5 = (b : ℤ) % 5 := by
  have := congrArg (fun n : ℕ => (n : ℤ)) h; simpa [Int.natCast_mod] using this

theorem mval_equiv {d A : ℕ} {p q : Fin d → ℕ} (h : TEquiv A p q) (Pe Qe : Bool) (R : List (Tm d)) :
    mval Pe Qe (evR p R) % 5 = mval Pe Qe (evR q R) % 5 := by
  have hl : ((evR p R).getLastD 0 : ℤ) % 5 = ((evR q R).getLastD 0 : ℤ) % 5 := by
    apply natCast_emod_eq
    unfold evR
    rcases R.eq_nil_or_concat with rfl | ⟨L, b, rfl⟩
    · rfl
    · simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil]
      rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_append_of_ne_nil _ (by simp)]
      simp only [List.getLast?_singleton, Option.getD_some]
      exact Tm.ev_mod h b
  have hh : ((evR p R).headD 0 : ℤ) % 5 = ((evR q R).headD 0 : ℤ) % 5 := by
    apply natCast_emod_eq
    unfold evR
    rcases R with _ | ⟨b, L⟩
    · rfl
    · simp only [List.map_cons, List.headD_cons]; exact Tm.ev_mod h b
  have hlen : (evR p R).length = (evR q R).length := by simp [evR]
  unfold mval
  rw [hlen]
  cases Pe <;> cases Qe <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem avals_equiv {d A : ℕ} {p q : Fin d → ℕ} (h : TEquiv A p q) (x : Bool × Option ℕ × Bool × Option ℕ)
    (hx : ctxSmall A x) (ms : List (List (Tm d))) (hms : ∀ R ∈ ms, Tm.small A R) :
    avals x.1 x.2.2.1 x.2.1 x.2.2.2 (ms.map (evR p)) = avals x.1 x.2.2.1 x.2.1 x.2.2.2 (ms.map (evR q)) := by
  induction ms with
  | nil => rfl
  | cons R ms ih =>
    have ih' := ih (fun R' hR' => hms R' (List.mem_cons_of_mem _ hR'))
    have hR := hms R (by simp)
    unfold avals at ih' ⊢
    simp only [List.map_cons, List.filter_cons]
    rw [mokB_equiv h x hx R hR]
    split
    · simp only [List.map_cons, ih', mval_equiv h]
    · exact ih'

theorem validM_equiv {d A m : ℕ} {p q : Fin d → ℕ} (h : TEquiv A p q) (x : Bool × Option ℕ × Bool × Option ℕ)
    (hx : ctxSmall A x) (ms : List (List (Tm d))) (hms : ∀ R ∈ ms, Tm.small A R) :
    validM m ms x p = validM m ms x q := by
  unfold validM; rw [avals_equiv h x hx ms hms]

/-- Riduzione al riquadro (Lemma T): se il modello è valido sul riquadro, lo è ovunque. -/
theorem validM_of_box {d A m : ℕ} (x : Bool × Option ℕ × Bool × Option ℕ) (hx : ctxSmall A x)
    (ms : List (List (Tm d))) (hms : ∀ R ∈ ms, Tm.small A R) (cond : (Fin d → ℕ) → Prop)
    (hcond : ∀ p q, TEquiv A p q → cond p → cond q)
    (hbox : ∀ q : Fin d → ℕ, (∀ i, q i ≤ d * (A + 5)) → cond q → validM m ms x q = true) :
    ∀ p, cond p → validM m ms x p = true := by
  intro p hp
  obtain ⟨q, hq, hb⟩ := lemmaT A p
  rw [validM_equiv hq x hx ms hms]
  exact hbox q hb (hcond p q hq hp)

/-- Il controllo del riquadro di D (preprint §4.5) su una lista di contesti, con `u ≤ x'`. -/
def chkDc (cs : List (Bool × Option ℕ × Bool × Option ℕ)) (B : ℕ) : Bool := cs.all fun x =>
  (List.range B).all fun y => (List.range B).all fun u => (List.range B).all fun x' =>
    !(u ≤ x') || (List.range B).all fun z => validM 5 msD x ![y, u, x', z]

end Crank
