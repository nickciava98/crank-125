import Crank.Sig
/-!
Certificati finiti del Teorema CC (preprint §4.5), classi U, C0, C1: `decide +kernel` sul riquadro del Lemma T
(verificati dal kernel, senza assiomi in più).
-/
namespace Crank

/-- I contesti di U che il modello dichiara non validi (preprint §4.5: le tre fusioni, più `q = 1`, che non ha
ordinate reali). -/
def badU : List (Bool × Option ℕ × Bool × Option ℕ) :=
  [(true, none, false, some 1), (true, none, false, some 3), (false, none, false, some 3),
    (false, some 0, false, some 3)]

theorem certU : ∀ x ∈ ctxs, x ∉ badU → validM 1 msU x Fin.elim0 = true := by decide +kernel

theorem ctxs_small : ∀ x ∈ ctxs, ctxSmall 3 x := by
  intro x hx
  simp only [ctxs, List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_append] at hx
  unfold ctxSmall
  rcases hx with ⟨pe, hpe, qq, hqq, rfl⟩
  constructor <;> intro a ha
  · rcases hpe with h | ⟨e, he, rfl⟩
    · simp_all
    · simp only [List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp_all <;> omega
  · rcases hqq with h | ⟨q, hq, rfl⟩
    · simp_all
    · simp only [List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp_all <;> omega

theorem ctxSmall_mono {A B : ℕ} (h : A ≤ B) {x : Bool × Option ℕ × Bool × Option ℕ} (hx : ctxSmall A x) :
    ctxSmall B x := ⟨fun a ha => (hx.1 a ha).trans h, fun a ha => (hx.2 a ha).trans h⟩

theorem msC0_small : ∀ R ∈ msC0, Tm.small 8 R := by
  unfold Tm.small; decide +kernel
theorem msC1_small : ∀ R ∈ msC1, Tm.small 4 R := by
  unfold Tm.small; decide +kernel
theorem msD_small : ∀ R ∈ msD, Tm.small 4 R := by
  unfold Tm.small; decide +kernel

def boxC0 : Bool := ctxs.all fun x => (List.range 14).all fun c => !(c % 5 = 1) || validM 5 msC0 x ![c]
def boxC1 : Bool := ctxs.all fun x => (List.range 19).all fun y => (List.range 19).all fun t =>
  !((y + t + 2) % 5 = 1) || validM 5 msC1 x ![y, t]

theorem boxC0_ok : boxC0 = true := by decide +kernel
theorem boxC1_ok : boxC1 = true := by decide +kernel

theorem fin1_eq (q : Fin 1 → ℕ) : q = ![q 0] := by
  funext i; fin_cases i; rfl
theorem fin2_eq (q : Fin 2 → ℕ) : q = ![q 0, q 1] := by
  funext i; fin_cases i <;> rfl

/-- **C0**: ogni cella di classe C0 è valida. -/
theorem certC0 (x) (hx : x ∈ ctxs) (p : Fin 1 → ℕ) (hp : p 0 % 5 = 1) : validM 5 msC0 x p = true := by
  refine validM_of_box (A := 8) x (ctxSmall_mono (by norm_num) (ctxs_small x hx)) msC0 msC0_small
    (fun p => p 0 % 5 = 1) (fun p q h hp => by rw [← h.1 0]; exact hp) ?_ p hp
  intro q hq hc
  have h1 := boxC0_ok
  unfold boxC0 at h1
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
  rw [fin1_eq q]
  rcases h1 x hx (q 0) (by have := hq 0; simp at this; omega) with h | h
  · exact absurd hc h
  · exact h

/-- **C1**: ogni cella di classe C1 è valida. -/
theorem certC1 (x) (hx : x ∈ ctxs) (p : Fin 2 → ℕ) (hp : (p 0 + p 1 + 2) % 5 = 1) :
    validM 5 msC1 x p = true := by
  refine validM_of_box (A := 4) x (ctxSmall_mono (by norm_num) (ctxs_small x hx)) msC1 msC1_small
    (fun p => (p 0 + p 1 + 2) % 5 = 1) (fun p q h hp => by have := h.1 0; have := h.1 1; omega) ?_ p hp
  intro q hq hc
  have h1 := boxC1_ok
  unfold boxC1 at h1
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
  rw [fin2_eq q]
  rcases h1 x hx (q 0) (by have := hq 0; omega) (q 1) (by have := hq 1; omega) with h | h
  · exact absurd hc h
  · exact h

end Crank
