import Crank.Defs
/-!
Corse di 1: `runs w = [a, t₁, …, t_r]`. Algebra della concatenazione (`glue`), legame con `code`, `ordered`, `rk`.
-/
namespace Crank

/-- Le corse di 1 separate dai 2: `[a, t₁, …, t_r]`. -/
def runs : List ℕ → List ℕ
  | [] => [0]
  | x :: w => if x = 2 then 0 :: runs w else ((runs w).headD 0 + 1) :: (runs w).tail

/-- Concatenazione di liste di corse: l'ultima corsa della prima si somma alla prima della seconda. -/
def glue : List ℕ → List ℕ → List ℕ
  | [], v => v
  | [a], [] => [a]
  | [a], b :: v => (a + b) :: v
  | a :: b :: u, v => a :: glue (b :: u) v

theorem runs_cons (x : ℕ) (w : List ℕ) : runs (x :: w) =
    if x = 2 then 0 :: runs w else ((runs w).headD 0 + 1) :: (runs w).tail := rfl

theorem runs_ne_nil : ∀ w : List ℕ, runs w ≠ []
  | [] => by simp [runs]
  | x :: w => by unfold runs; split <;> simp

theorem runs_cons_eq (w : List ℕ) : ∃ h t, runs w = h :: t := by
  rcases h : runs w with _ | ⟨h', t⟩
  · exact absurd h (runs_ne_nil w)
  · exact ⟨h', t, rfl⟩

theorem code_eq : ∀ w : List ℕ, code w = ((runs w).headD 0, (runs w).tail)
  | [] => rfl
  | x :: w => by
    obtain ⟨h, t, e⟩ := runs_cons_eq w
    have ih := code_eq w
    rw [e] at ih
    simp only [code, runs, e, ih]
    split <;> simp

theorem runs_append : ∀ u v : List ℕ, runs (u ++ v) = glue (runs u) (runs v)
  | [], v => by
    obtain ⟨h, t, e⟩ := runs_cons_eq v
    simp [runs, e, glue]
  | x :: u, v => by
    have ih := runs_append u v
    obtain ⟨h, t, e⟩ := runs_cons_eq u
    obtain ⟨h2, t2, e2⟩ := runs_cons_eq v
    rw [List.cons_append, runs_cons, runs_cons, ih, e, e2]
    by_cases hx : x = 2
    · simp only [hx, ite_true]
      rfl
    · simp only [hx, ite_false]
      rcases t with _ | ⟨c, t'⟩
      · simp [glue]; omega
      · simp [glue]

theorem glue_cons_eq : ∀ u v : List ℕ, u ≠ [] → ∃ c r, glue u v = c :: r
  | [], _, h => absurd rfl h
  | [a], [], _ => ⟨a, [], rfl⟩
  | [a], b :: v, _ => ⟨a + b, v, rfl⟩
  | a :: b :: u, v, _ => ⟨a, glue (b :: u) v, rfl⟩

theorem glue_assoc : ∀ u v w : List ℕ, v ≠ [] → glue (glue u v) w = glue u (glue v w)
  | [], v, w, _ => rfl
  | [a], [b], w, _ => by
    rcases w with _ | ⟨c, w⟩ <;> simp [glue]; omega
  | [a], b :: c :: v, w, _ => by simp [glue]
  | a :: b :: u, v, w, hv => by
    obtain ⟨c, r, hc⟩ := glue_cons_eq (b :: u) v (by simp)
    simp only [glue]
    rw [hc]
    simp only [glue]
    rw [← hc, glue_assoc (b :: u) v w hv]

theorem ordered_runs (w : List ℕ) : ordered w = nondecr (runs w).tail := by
  simp [ordered, code_eq]

theorem nondecr_iff : ∀ l : List ℕ, nondecr l = true ↔ l.IsChain (· ≤ ·)
  | [] => by simp [nondecr]
  | [a] => by simp [nondecr]
  | a :: b :: l => by
    simp only [nondecr, Bool.and_eq_true, decide_eq_true_eq, List.isChain_cons_cons]
    rw [nondecr_iff (b :: l)]

end Crank
