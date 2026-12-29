import Crank.Decomp
/-!
Dalla cella reale al modello (preprint §4.3): i valori `rk mod 5` delle ordinate di una cella `P X Q` sono quelli del
modello traslati di una costante, e la validità non cambia per traslazione.
-/
namespace Crank

/-- Traslazione di un residuo. -/
def sh (c : ℤ) (v : ℕ) : ℕ := (((v : ℤ) + c) % 5).toNat

theorem sh_lt (c : ℤ) (v : ℕ) : sh c v < 5 := by unfold sh; omega

theorem sh_iff (c : ℤ) (x i : ℕ) (hx : x < 5) (hi : i < 5) : sh c x = i ↔ x = sh (-c) i := by
  unfold sh; omega

theorem sh_sh (c d : ℤ) (v : ℕ) : sh c (sh d v) = sh (c + d) v := by unfold sh; omega

theorem count_map_sh (c : ℤ) (vs : List ℕ) (hv : ∀ v ∈ vs, v < 5) (i : ℕ) (hi : i < 5) :
    (vs.map (sh c)).count i = vs.count (sh (-c) i) := by
  rw [List.count_eq_countP, List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro x hx
  simp only [Function.comp_apply, beq_iff_eq]
  exact sh_iff c x i (hv x hx) hi

theorem aok_sh (m : ℕ) (c : ℤ) (vs : List ℕ) (hv : ∀ v ∈ vs, v < 5) : aok m (vs.map (sh c)) = aok m vs := by
  unfold aok
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h i hi
    have := h (sh c i) (sh_lt c i)
    rw [count_map_sh c vs hv _ (sh_lt c i), sh_sh, show -c + c = 0 by ring] at this
    have e : sh 0 i = i := by unfold sh; omega
    rwa [e] at this
  · intro h i hi
    rw [count_map_sh c vs hv i hi]
    exact h _ (sh_lt _ _)

theorem avals_lt (Pe Qe : Bool) (e q : Option ℕ) (rs : List (List ℕ)) : ∀ v ∈ avals Pe Qe e q rs, v < 5 := by
  intro v hv
  simp only [avals, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  omega

theorem valid_eq (C : List (List ℕ × List ℕ)) : valid C = aok (C.length / 5) (vals C) := rfl

/-- I valori delle ordinate di una lista di parole. -/
def valsW (ws : List (List ℕ)) : List ℕ := (ws.filter ordered).map (fun y => ((rk y) % 5).toNat)

theorem vals_eq (C : List (List ℕ × List ℕ)) : vals C = valsW (C.map Prod.snd) := by
  simp [vals, valsW, List.filter_map, List.map_map, Function.comp_def]

theorem valsW_rel (Pe Qe : Bool) (e q : Option ℕ) (c : ℤ) :
    ∀ (ws : List (List ℕ)) (rs : List (List ℕ)), List.Forall₂ (fun y r => ordered y = mokB Pe e q r ∧
      (ordered y = true → rk y % 5 = (mval Pe Qe r + c) % 5)) ws rs →
      valsW ws = (avals Pe Qe e q rs).map (sh c)
  | [], [], _ => rfl
  | y :: ws, r :: rs, List.Forall₂.cons ⟨h1, h2⟩ h => by
    have ih := valsW_rel Pe Qe e q c ws rs h
    unfold valsW avals at ih ⊢
    simp only [List.filter_cons, h1]
    split
    · rename_i hr
      simp only [List.map_cons, ih, List.cons.injEq, and_true]
      rw [h2 (h1.trans hr)]
      unfold sh; omega
    · exact ih

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a ∈ l₁, ∀ b, R a b → S a b) → List.Forall₂ S l₁ l₂
  | [], [], _, _ => List.Forall₂.nil
  | a :: _, b :: _, List.Forall₂.cons h t, H =>
    List.Forall₂.cons (H a (by simp) b h) (forall₂_imp_mem t (fun a' ha' => H a' (by simp [ha'])))

/-! ### Lemma L applicato a un prefisso e un suffisso dei Lemmi P e Q -/

theorem ctx_of (L m : ℕ) (P Q : List ℕ) (hP : IsPre L P) (hQ : IsSuf m Q) : Ctx P Q := by
  constructor
  · obtain ⟨l, _, hu, rfl⟩ := hP
    rcases l.eq_nil_or_concat with rfl | ⟨l', u, rfl⟩
    · left; rfl
    · right
      have := hu u (by simp)
      simp only [units, List.mem_cons, List.mem_nil_iff, or_false] at this
      rcases this with rfl | rfl | rfl
      · exact ⟨l'.flatten ++ [1, 1, 1], by simp⟩
      · exact ⟨l'.flatten ++ [1, 2], by simp⟩
      · exact ⟨l'.flatten ++ [2, 1], by simp⟩
  · obtain ⟨l, _, hu, rfl⟩ := isSuf_flatten m Q hQ
    rcases l with _ | ⟨u, l⟩
    · left; rfl
    · right
      have := hu u (by simp)
      simp only [runits, List.mem_cons, List.mem_nil_iff, or_false] at this
      rcases this with rfl | rfl | rfl
      · exact ⟨[1, 1, 1] ++ l.flatten, by simp⟩
      · exact ⟨[2, 1] ++ l.flatten, by simp⟩
      · exact ⟨[1, 2] ++ l.flatten, by simp⟩

theorem mokB_iff (Pe : Bool) (e q : Option ℕ) (r : List ℕ) : mokB Pe e q r = true ↔ mok Pe e q r := by
  unfold mokB mok; split <;> exact nondecr_iff _

theorem member_rel (L m : ℕ) (P X Q : List ℕ) (hP : IsPre L P) (hQ : IsSuf m Q) (hX : IsWord X)
    (hs : (P ++ X ++ Q).sum % 5 = 4) (hcP : (rhoP P).tail.IsChain (· ≤ ·)) (hcQ : (rhoQ Q).IsChain (· ≤ ·)) :
    ordered (P ++ X ++ Q) = mokB (ctxOf P Q).1 (ctxOf P Q).2.1 (ctxOf P Q).2.2.2 (runs X) ∧
      rk (P ++ X ++ Q) % 5 = (mval (ctxOf P Q).1 (ctxOf P Q).2.2.1 (runs X) + CPQ P Q) % 5 := by
  have hc := ctx_of L m P Q hP hQ
  refine ⟨?_, ?_⟩
  · rw [Bool.eq_iff_iff, mokB_iff]; exact ordered_PXQ P X Q hc hcP hcQ
  · have hw : IsWord (P ++ X ++ Q) := isWord_append.mpr
      ⟨isWord_append.mpr ⟨isPre_word L P hP, hX⟩, isSuf_word m Q hQ⟩
    rw [rk_eq_V _ hw hs, V_PXQ P X Q hc]; rfl

theorem tail_append_of_ne {A B : List ℕ} (h : A ≠ []) : (A ++ B).tail = A.tail ++ B := by
  obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil h; rfl

/-- Una parola ordinata della cella dà le catene del Lemma C. -/
theorem chains_of_ordered (L m : ℕ) (P X Q : List ℕ) (hP : IsPre L P) (hQ : IsSuf m Q)
    (ho : ordered (P ++ X ++ Q) = true) :
    (rhoP P).tail.IsChain (· ≤ ·) ∧ (rhoQ Q).IsChain (· ≤ ·) ∧ (rhoP P ++ runs X ++ rhoQ Q).tail.IsChain (· ≤ ·) := by
  rw [ordered_runs, nondecr_iff, runs_PXQ P X Q (ctx_of L m P Q hP hQ)] at ho
  refine ⟨?_, ?_, ho⟩
  · by_cases h : rhoP P = []
    · rw [h]; exact List.IsChain.nil
    · rw [List.append_assoc, tail_append_of_ne h] at ho; exact ho.left_of_append
  · rw [tail_append_of_ne (by simp [runs_ne_nil])] at ho; exact ho.right_of_append

/-- **Validità di una cella `P X Q` dal modello.** -/
theorem valid_PXQ (L m : ℕ) (P Q : List ℕ) (hP : IsPre L P) (hQ : IsSuf m Q) (C : List (List ℕ × List ℕ))
    (Xs : List (List ℕ)) (hC : C.map Prod.snd = Xs.map (fun X => P ++ X ++ Q)) (hXw : ∀ X ∈ Xs, IsWord X)
    (hsum : ∀ X ∈ Xs, (P ++ X ++ Q).sum % 5 = 4) (mm : ℕ) (hlen : C.length = 5 * mm)
    (rs : List (List ℕ)) (c' : ℤ)
    (hrel : (rhoP P).tail.IsChain (· ≤ ·) → (rhoQ Q).IsChain (· ≤ ·) →
      (∃ X ∈ Xs, (rhoP P ++ runs X ++ rhoQ Q).tail.IsChain (· ≤ ·)) →
      List.Forall₂ (fun X r => mokB (ctxOf P Q).1 (ctxOf P Q).2.1 (ctxOf P Q).2.2.2 (runs X) =
        mokB (ctxOf P Q).1 (ctxOf P Q).2.1 (ctxOf P Q).2.2.2 r ∧
        mval (ctxOf P Q).1 (ctxOf P Q).2.2.1 (runs X) = mval (ctxOf P Q).1 (ctxOf P Q).2.2.1 r + c') Xs rs) :
    valid C = true ∨ ((rhoP P).tail.IsChain (· ≤ ·) ∧ (rhoQ Q).IsChain (· ≤ ·) ∧
      (∃ X ∈ Xs, ordered (P ++ X ++ Q) = true) ∧
      valid C = aok mm (avals (ctxOf P Q).1 (ctxOf P Q).2.2.1 (ctxOf P Q).2.1 (ctxOf P Q).2.2.2 rs)) := by
  by_cases hex : ∃ X ∈ Xs, ordered (P ++ X ++ Q) = true
  · right
    obtain ⟨X0, hX0, ho⟩ := hex
    obtain ⟨hcP, hcQ, hc0⟩ := chains_of_ordered L m P X0 Q hP hQ ho
    have hF := hrel hcP hcQ ⟨X0, hX0, hc0⟩
    refine ⟨hcP, hcQ, ⟨X0, hX0, ho⟩, ?_⟩
    have hF2 : List.Forall₂ (fun y r => ordered y = mokB (ctxOf P Q).1 (ctxOf P Q).2.1 (ctxOf P Q).2.2.2 r ∧
        (ordered y = true → rk y % 5 = (mval (ctxOf P Q).1 (ctxOf P Q).2.2.1 r + (CPQ P Q + c')) % 5))
        (Xs.map (fun X => P ++ X ++ Q)) rs := by
      rw [List.forall₂_map_left_iff]
      refine forall₂_imp_mem hF (fun X hX r ⟨h1, h2⟩ => ?_)
      obtain ⟨e1, e2⟩ := member_rel L m P X Q hP hQ (hXw X hX) (hsum X hX) hcP hcQ
      refine ⟨e1.trans h1, fun _ => ?_⟩
      rw [e2, h2]; ring_nf
    rw [valid_eq, vals_eq, hC, valsW_rel _ _ _ _ _ _ _ hF2, hlen, aok_sh _ _ _ (avals_lt _ _ _ _ _)]
    congr 1; omega
  · left
    push Not at hex
    have : vals C = [] := by
      rw [vals_eq, hC]
      simp only [valsW, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_map]
      rintro _ ⟨X, hX, rfl⟩
      simpa using hex X hX
    simp [valid, this]

end Crank
