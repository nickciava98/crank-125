import Crank.Structure
import Crank.Runs
/-!
**Lemma L** (preprint §4.3), formale: per `y = P ++ X ++ Q` con `P` vuoto o finito con un 2 e `Q` vuoto o iniziato
con un 2, l'ordine di `y` e il suo rank mod 5 dipendono da `X` solo attraverso `runs X`, e dal contesto solo attraverso
l'ultima coda chiusa di `P`, la prima coda di `Q` e il fatto che siano vuoti.
-/
namespace Crank

theorem glue_eq : ∀ (a : List ℕ) (ha : a ≠ []) (b : ℕ) (v : List ℕ),
    glue a (b :: v) = a.dropLast ++ [a.getLast ha + b] ++ v
  | [], ha, _, _ => absurd rfl ha
  | [x], _, b, v => by simp [glue]
  | x :: y :: a, _, b, v => by
    simp only [glue]
    rw [glue_eq (y :: a) (by simp) b v]
    simp [List.dropLast_cons₂, List.getLast_cons_cons]

theorem glue_snoc_zero (A V : List ℕ) (hV : V ≠ []) : glue (A ++ [0]) V = A ++ V := by
  obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil hV
  rw [glue_eq _ (by simp)]; simp

theorem glue_zero_cons (V B : List ℕ) (hV : V ≠ []) : glue V (0 :: B) = V ++ B := by
  rw [glue_eq V hV]; simp [List.dropLast_append_getLast hV]

theorem glue_ne_nil (u v : List ℕ) (hu : u ≠ []) (hv : v ≠ []) : glue u v ≠ [] := by
  obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hv
  rw [glue_eq u hu]; simp

theorem runs_snoc_two (P : List ℕ) : ∃ A, runs (P ++ [2]) = A ++ [0] ∧ A ≠ [] := by
  rw [runs_append]
  have : runs [2] = [0, 0] := rfl
  rw [this, glue_eq _ (runs_ne_nil P)]
  exact ⟨(runs P).dropLast ++ [(runs P).getLast (runs_ne_nil P) + 0], by simp, by simp⟩

theorem runs_cons_two (Q : List ℕ) : runs (2 :: Q) = 0 :: runs Q := rfl

theorem chain_split2 (A C : List ℕ) :
    (A ++ C).IsChain (· ≤ ·) ↔ (A ++ C.head?.toList).IsChain (· ≤ ·) ∧ C.IsChain (· ≤ ·) := by
  rw [List.isChain_append, List.isChain_append]
  rcases C with _ | ⟨c, C⟩
  · simp
  · simp only [List.head?_cons, Option.toList_some, List.isChain_singleton, List.mem_cons, Option.mem_def,
      Option.some.injEq, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, fun x hx y hy => h3 x hx y hy⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩

theorem toList_getLast? (o : Option ℕ) : o.toList.getLast? = o := by cases o <;> rfl
theorem toList_head? (o : Option ℕ) : o.toList.head? = o := by cases o <;> rfl
theorem chain_toList (o : Option ℕ) : o.toList.IsChain (· ≤ ·) := by cases o <;> simp

theorem chain_split3 (A B C : List ℕ) (hB : B ≠ []) :
    (A ++ B ++ C).IsChain (· ≤ ·) ↔ A.IsChain (· ≤ ·) ∧ C.IsChain (· ≤ ·) ∧
      (A.getLast?.toList ++ B ++ C.head?.toList).IsChain (· ≤ ·) := by
  have h1 : (A ++ B).getLast? = B.getLast? := List.getLast?_append_of_ne_nil _ hB
  have h2 : (A.getLast?.toList ++ B).getLast? = B.getLast? := List.getLast?_append_of_ne_nil _ hB
  rw [List.isChain_append, List.isChain_append, List.isChain_append, List.isChain_append, h1, h2,
    toList_getLast?, toList_head?]
  simp only [chain_toList, true_and]
  tauto

/-- Valore uniforme del rank mod 5 dalle corse. -/
def V (r : List ℕ) : ℤ := (r.getLastD 0 : ℤ) + 3 - (r.headD 0 : ℤ) - r.length

theorem runs_sum_of_tail_nil : ∀ w : List ℕ, IsWord w → (runs w).tail = [] → runs w = [w.sum]
  | [], _, _ => rfl
  | x :: w, hw, h => by
    obtain ⟨hx, hw'⟩ := isWord_cons.mp hw
    obtain ⟨a, t, e⟩ := runs_cons_eq w
    rw [runs_cons, e] at h ⊢
    by_cases h2 : x = 2
    · simp [h2] at h
    · simp only [h2, if_false, List.tail_cons] at h
      subst h
      have := runs_sum_of_tail_nil w hw' (by rw [e]; rfl)
      rw [e] at this
      simp at this
      rcases hx with rfl | rfl
      · simp [h2, this]; omega
      · exact absurd rfl h2

theorem rk_eq_V (w : List ℕ) (hw : IsWord w) (hs : w.sum % 5 = 4) : rk w % 5 = V (runs w) % 5 := by
  unfold rk V
  rw [code_eq]
  obtain ⟨a, t, e⟩ := runs_cons_eq w
  rcases ht : t.getLast? with _ | tl
  · have : t = [] := List.getLast?_eq_none_iff.mp ht
    subst this
    have h1 := runs_sum_of_tail_nil w hw (by rw [e]; rfl)
    rw [e] at h1
    simp only [List.cons.injEq, and_true] at h1
    simp only [e, List.tail_cons, List.getLast?_nil, List.getLastD_cons, List.getLastD_nil, List.headD_cons,
      List.length_cons, List.length_nil, h1]
    omega
  · have htne : t ≠ [] := by rintro rfl; simp at ht
    have hl : (a :: t).getLastD 0 = tl := by
      rw [List.getLastD_eq_getLast?, List.getLast?_cons, ht]; rfl
    simp only [e, List.tail_cons, ht, hl, List.headD_cons, List.length_cons]
    push_cast; ring_nf

/-- Il modello: valore. `Pe`, `Qe` dicono se il prefisso e il suffisso sono vuoti. -/
def mval (Pe Qe : Bool) (r : List ℕ) : ℤ :=
  (if Qe then (r.getLastD 0 : ℤ) else 0) - (if Pe then (r.headD 0 : ℤ) else 0) - r.length

/-- Il modello: ordine. `e` è l'ultima coda chiusa del prefisso, `q` la prima coda del suffisso. -/
def mok (Pe : Bool) (e q : Option ℕ) (r : List ℕ) : Prop :=
  if Pe then (r.tail ++ q.toList).IsChain (· ≤ ·) else (e.toList ++ r ++ q.toList).IsChain (· ≤ ·)

/-- Forma di un contesto: `P` vuoto o finito con un 2, `Q` vuoto o iniziato con un 2. -/
structure Ctx (P Q : List ℕ) : Prop where
  hP : P = [] ∨ ∃ P', P = P' ++ [2]
  hQ : Q = [] ∨ ∃ Q', Q = 2 :: Q'

/-- Le corse di `P` senza lo 0 finale (vuote se `P` è vuoto) e quelle di `Q` senza lo 0 iniziale. -/
def rhoP (P : List ℕ) : List ℕ := if P = [] then [] else (runs P).dropLast
def rhoQ (Q : List ℕ) : List ℕ := if Q = [] then [] else (runs Q).tail

theorem runs_PXQ (P X Q : List ℕ) (h : Ctx P Q) :
    runs (P ++ X ++ Q) = rhoP P ++ runs X ++ rhoQ Q := by
  have hX := runs_ne_nil X
  have hnil : runs ([] : List ℕ) = [0] := rfl
  rw [runs_append, runs_append, glue_assoc _ _ _ hX]
  have hXQ : glue (runs X) (runs Q) = runs X ++ rhoQ Q := by
    rcases h.hQ with rfl | ⟨Q', rfl⟩
    · rw [hnil, show ([0] : List ℕ) = 0 :: [] from rfl, glue_zero_cons _ _ hX]; simp [rhoQ]
    · rw [runs_cons_two, glue_zero_cons _ _ hX]; simp [rhoQ, runs_cons_two]
  rw [hXQ]
  rcases h.hP with rfl | ⟨P', rfl⟩
  · rw [hnil]
    obtain ⟨b, v, hr⟩ := runs_cons_eq X
    rw [hr]; simp [glue, rhoP]
  · obtain ⟨A, hA, _⟩ := runs_snoc_two P'
    rw [hA, glue_snoc_zero _ _ (by simp [hX])]
    simp [rhoP, hA]

theorem rhoP_ne_nil (P : List ℕ) (h : Ctx P Q) (hP : P ≠ []) : rhoP P ≠ [] := by
  rcases h.hP with rfl | ⟨P', rfl⟩
  · exact absurd rfl hP
  · obtain ⟨A, hA, hA0⟩ := runs_snoc_two P'
    simp [rhoP, hA, hA0]

theorem rhoQ_ne_nil (Q : List ℕ) (h : Ctx P Q) (hQ : Q ≠ []) : rhoQ Q ≠ [] := by
  rcases h.hQ with rfl | ⟨Q', rfl⟩
  · exact absurd rfl hQ
  · simp [rhoQ, runs_cons_two, runs_ne_nil]

theorem rhoP_nil : rhoP [] = [] := rfl
theorem rhoQ_nil : rhoQ [] = [] := rfl

/-- **Lemma L**, ordine: con le code chiuse di `P` e quelle di `Q` non decrescenti, `P ++ X ++ Q` è ordinata se e
solo se lo è il modello. -/
theorem ordered_PXQ (P X Q : List ℕ) (h : Ctx P Q) (hcP : (rhoP P).tail.IsChain (· ≤ ·))
    (hcQ : (rhoQ Q).IsChain (· ≤ ·)) :
    ordered (P ++ X ++ Q) = true ↔ mok P.isEmpty (rhoP P).tail.getLast? (rhoQ Q).head? (runs X) := by
  rw [ordered_runs, nondecr_iff, runs_PXQ P X Q h]
  have hX := runs_ne_nil X
  by_cases hP : P = []
  · subst hP
    simp only [rhoP_nil, List.nil_append, mok, List.isEmpty_nil, if_true]
    obtain ⟨b, v, hr⟩ := runs_cons_eq X
    rw [hr, List.cons_append, List.tail_cons, chain_split2]
    simp [hcQ]
  · obtain ⟨a, A, hA⟩ := List.exists_cons_of_ne_nil (rhoP_ne_nil P h hP)
    have hPe : P.isEmpty = false := by simpa using hP
    rw [hA] at hcP ⊢
    simp only [mok, hPe, List.cons_append, List.tail_cons, List.append_assoc]
    rw [← List.append_assoc, chain_split3 A (runs X) (rhoQ Q) hX]
    simp only [List.tail_cons] at hcP
    simp [hcP, hcQ]

/-- Costante del Lemma L. -/
def CPQ (P Q : List ℕ) : ℤ :=
  (if Q = [] then 0 else ((rhoQ Q).getLastD 0 : ℤ)) + 3 - (if P = [] then 0 else ((rhoP P).headD 0 : ℤ))
    - (rhoP P).length - (rhoQ Q).length

/-- **Lemma L**, rank: il valore delle corse di `P ++ X ++ Q` è quello del modello più una costante. -/
theorem V_PXQ (P X Q : List ℕ) (h : Ctx P Q) :
    V (runs (P ++ X ++ Q)) = mval P.isEmpty Q.isEmpty (runs X) + CPQ P Q := by
  rw [runs_PXQ P X Q h]
  have hX := runs_ne_nil X
  unfold V mval CPQ
  by_cases hP : P = [] <;> by_cases hQ : Q = []
  · subst hP hQ; simp [rhoP_nil, rhoQ_nil]; ring
  · subst hP
    obtain ⟨b, B, hB⟩ := List.exists_cons_of_ne_nil (rhoQ_ne_nil Q h hQ)
    have hQe : Q.isEmpty = false := by simpa using hQ
    obtain ⟨c, C, hC⟩ := List.exists_cons_of_ne_nil hX
    simp only [rhoP_nil, List.nil_append, hB, hC, hQe, hQ, List.isEmpty_nil, ite_true, ite_false]
    rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ (by simp)]
    simp; ring
  · subst hQ
    obtain ⟨a, A, hA⟩ := List.exists_cons_of_ne_nil (rhoP_ne_nil P h hP)
    have hPe : P.isEmpty = false := by simpa using hP
    obtain ⟨c, C, hC⟩ := List.exists_cons_of_ne_nil hX
    simp only [rhoQ_nil, List.append_nil, hA, hC, hPe, hP, List.isEmpty_nil, ite_true, ite_false]
    rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.cons_append, List.getLast?_cons,
      List.getLast?_append_of_ne_nil _ (by simp)]
    simp only [List.getLast?_cons, Option.getD_some, List.headD_cons, List.length_cons, List.length_append,
      List.length_nil]
    push_cast; ring
  · obtain ⟨a, A, hA⟩ := List.exists_cons_of_ne_nil (rhoP_ne_nil P h hP)
    obtain ⟨b, B, hB⟩ := List.exists_cons_of_ne_nil (rhoQ_ne_nil Q h hQ)
    have hPe : P.isEmpty = false := by simpa using hP
    have hQe : Q.isEmpty = false := by simpa using hQ
    simp only [hA, hB, hPe, hQe, hP, hQ, ite_false]
    rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ (by simp)]
    simp; ring

end Crank
