import Crank.CA.Data
import Crank.Models
/-!
Il modello d'ordine (Lemma L′ del ramo C §11) e il conteggio potato `cntC`: il numero di scelte di un pezzo per
posizione la cui concatenazione è non decrescente, calcolato posizione per posizione.
-/
namespace Crank.CA
open Crank

/-- Tutte le scelte, una per posizione. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | A :: As => A.flatMap fun a => (choices As).map (a :: ·)

/-- Conteggio potato: scelte `rs` con `a ++ rs.flatten ++ post` non decrescente. -/
def cntC (a : Option ℕ) : List (List (List ℕ)) → Option ℕ → ℕ
  | [], post => if nondecr (a.toList ++ post.toList) then 1 else 0
  | R :: Rs, post =>
    (R.map fun r => if nondecr (a.toList ++ r) then cntC (a.toList ++ r).getLast? Rs post else 0).sum

theorem nondecr_append (A B : List ℕ) :
    nondecr (A ++ B) = (nondecr A && nondecr (A.getLast?.toList ++ B)) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, nondecr_iff, nondecr_iff, nondecr_iff, List.isChain_append,
    List.isChain_append]
  rcases A.getLast? with _ | x <;> simp

theorem len_filter_flatMap {α β : Type} (A : List α) (g : α → List β) (p : β → Bool) :
    ((A.flatMap g).filter p).length = (A.map fun a => ((g a).filter p).length).sum := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [List.filter_append, ih]

theorem cntC_spec : ∀ (Rs : List (List (List ℕ))) (a post : Option ℕ),
    ((choices Rs).filter (fun rs => nondecr (a.toList ++ rs.flatten ++ post.toList))).length = cntC a Rs post
  | [], a, post => by
    simp only [choices, cntC, List.flatten_nil, List.append_nil]
    split <;> simp [*]
  | R :: Rs, a, post => by
    simp only [choices, cntC]
    rw [len_filter_flatMap]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [List.filter_map, List.length_map]
    have e : ∀ rs : List (List ℕ), nondecr (a.toList ++ (r :: rs).flatten ++ post.toList) =
        (nondecr (a.toList ++ r) && nondecr ((a.toList ++ r).getLast?.toList ++ rs.flatten ++ post.toList)) := by
      intro rs
      rw [List.flatten_cons, ← List.append_assoc, List.append_assoc (a.toList ++ r), nondecr_append,
        List.append_assoc]
    simp only [Function.comp_def, e]
    by_cases h : nondecr (a.toList ++ r) = true
    · simp only [h, Bool.true_and, ite_true]
      exact cntC_spec Rs _ post
    · simp only [Bool.not_eq_true] at h
      simp [h]

theorem choices_map {α β : Type} (φ : α → β) : ∀ As : List (List α),
    choices (As.map (List.map φ)) = (choices As).map (List.map φ)
  | [] => rfl
  | A :: As => by
    simp only [List.map_cons, choices, choices_map φ As, List.map_flatMap, List.flatMap_map, List.map_map]
    rfl

theorem tuples_eq : ∀ ss : List ℕ, tuples ss = choices (ss.map wordsOf)
  | [] => rfl
  | s :: ss => by simp only [tuples, List.map_cons, choices, tuples_eq ss]

/-- `mokB` dal `mok` di `LemmaL`. -/
theorem mokB_iff (Pe : Bool) (e q : Option ℕ) (r : List ℕ) : mokB Pe e q r = true ↔ mok Pe e q r := by
  unfold mokB mok
  cases Pe <;> simp [nondecr_iff]

/-- Una parola ordinata `P X Q` soddisfa il modello del suo contesto. -/
theorem ordered_imp_mokB (P X Q : List ℕ) (h : Ctx P Q) (ho : ordered (P ++ X ++ Q) = true) :
    mokB P.isEmpty (rhoP P).tail.getLast? (rhoQ Q).head? (runs X) = true := by
  have hc : (runs (P ++ X ++ Q)).tail.IsChain (· ≤ ·) := (nondecr_iff _).mp (by rw [← ordered_runs]; exact ho)
  rw [runs_PXQ P X Q h] at hc
  have hX := runs_ne_nil X
  have hcP : (rhoP P).tail.IsChain (· ≤ ·) := by
    by_cases hP : rhoP P = []
    · rw [hP]; simp
    · rw [List.append_assoc, tail_append_of_ne hP] at hc
      exact (List.isChain_append.mp hc).1
  have hcQ : (rhoQ Q).IsChain (· ≤ ·) := by
    by_cases hP : rhoP P = []
    · rw [hP, List.nil_append, tail_append_of_ne hX] at hc
      exact (List.isChain_append.mp hc).2.1
    · rw [List.append_assoc, tail_append_of_ne hP] at hc
      exact (List.isChain_append.mp (List.isChain_append.mp hc).2.1).2.1
  exact (mokB_iff _ _ _ _).mpr ((ordered_PXQ P X Q h hcP hcQ).mp ho)

theorem filter_len_mono {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (by simp [hb]))
    by_cases hp : p a = true
    · simp [List.filter_cons, hp, h a (by simp) hp]; omega
    · by_cases hq : q a = true <;> simp [List.filter_cons, hp, hq] <;> omega

/-- Le liste di corse delle parole di somma `s`. -/
def RS (s : ℕ) : List (List ℕ) := (wordsOf s).map runs

theorem RS_ne (s : ℕ) : ∀ r ∈ RS s, r ≠ [] := by
  intro r hr; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hr; exact runs_ne_nil w

/-- Il conteggio del certificato per una cella a un blocco: contesto `Pe, e, q`, somme dei pezzi `ss`. -/
def cnt1 (Pe : Bool) (e q : Option ℕ) : List ℕ → ℕ
  | [] => 0
  | s :: ss => if Pe then cntC none (((RS s).map List.tail) :: ss.map RS) q else cntC e ((s :: ss).map RS) q

theorem cnt1_spec (Pe : Bool) (e q : Option ℕ) (s : ℕ) (ss : List ℕ) :
    ((tuples (s :: ss)).filter (fun fs => mokB Pe e q (fs.map runs).flatten)).length = cnt1 Pe e q (s :: ss) := by
  rw [tuples_eq]
  have e1 : ((choices ((s :: ss).map wordsOf)).filter (fun fs => mokB Pe e q (fs.map runs).flatten)).length =
      ((choices ((s :: ss).map RS)).filter (fun rs => mokB Pe e q rs.flatten)).length := by
    have : (s :: ss).map RS = ((s :: ss).map wordsOf).map (List.map runs) := by simp [RS, Function.comp_def]
    rw [this, choices_map, List.filter_map, List.length_map]; rfl
  rw [e1]
  cases Pe
  · simp only [cnt1, Bool.false_eq_true, ite_false]
    rw [← cntC_spec]; rfl
  · simp only [cnt1, ite_true]
    rw [← cntC_spec]
    simp only [List.map_cons, choices, List.flatMap_map, len_filter_flatMap]
    congr 1
    apply List.map_congr_left
    intro r hr
    rw [List.filter_map, List.filter_map, List.length_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro rs _
    simp only [Function.comp_def, mokB, ite_true, List.flatten_cons, Option.toList_none, List.nil_append]
    rw [tail_append_of_ne (RS_ne s r hr), List.append_assoc]

end Crank.CA
