import Crank.K125.Series
/-! # K125: no product form `F_e` with `|j| ≤ 3`, `|e_j| ≤ 5` is equidistributed mod 125

The space `Π(3,5)` of row 5: every `e ∈ {-5..5}^7` with `∑ e_j = 1` (902 839 vectors). For each
`N ∈ {74, 99, 124}`, `D_e = [q^N] F_e(z,q)` in `ℤ[ℤ/125]` is not equidistributed: its evaluation at
`g` (order 25 in `ZMod P`) is nonzero. Same principle and meet-in-the-middle as `Crank.K125.Prod`,
with the truncation order `N` and the exponent range as parameters. -/
namespace Crank.K125.Prod5
open Crank.K125 Crank.K125.Prod

/-- The exponents `-5, …, 5`. -/
def es : List ℤ := [-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5]

/-- The vectors `e ∈ {-5..5}^n`. -/
def cube5 : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => es.flatMap fun x => (cube5 n).map (x :: ·)

/-- The 902 839 vectors `e ∈ {-5..5}^7` with `∑ e_j = 1`. -/
def Theta5 : List (List ℤ) := (cube5 7).filter fun e => e.sum = 1

/-- `D_e = [q^N] F_e(z,q)` in `ℤ[ℤ/125]`. -/
noncomputable def Dist5 (N : ℕ) (e : List ℤ) : AddMonoidAlgebra ℤ (ZMod 125) :=
  (Fser y0 (js.zip e) N).getD N 0

theorem phi_Dist5 (N : ℕ) (e : List ℤ) : phi (Dist5 N e) = (Fser yP (js.zip e) N).getD N 0 := by
  rw [Dist5, getD_Fser]
  simp only [phi_y0]

/-- The pairs `(j, e_j) ∈ {-3..3} × {-5..5}`. -/
def pairs5 : List (ℤ × ℤ) := js.flatMap fun j => es.map fun x => (j, x)

/-- Table of the 77 factors at order `N`. -/
def tab5 (N : ℕ) : List ((ℤ × ℤ) × Array (ZMod P)) := pairs5.map fun p => (p, factor yP N p)

/-- Table lookup (computed if missing). -/
def look5 (N : ℕ) : List ((ℤ × ℤ) × Array (ZMod P)) → ℤ × ℤ → Array (ZMod P)
  | [], p => factor yP N p
  | (q, v) :: t, p => if q = p then v else look5 N t p

theorem look5_tab (N : ℕ) (p : ℤ × ℤ) : look5 N (tab5 N) p = factor yP N p := by
  have key : ∀ L : List ((ℤ × ℤ) × Array (ZMod P)), (∀ x ∈ L, x.2 = factor yP N x.1) →
      look5 N L p = factor yP N p := by
    intro L hL
    induction L with
    | nil => rfl
    | cons x t ih =>
      obtain ⟨q, v⟩ := x
      simp only [look5]
      split_ifs with h
      · subst h; exact hL (q, v) (by simp)
      · exact ih fun x hx => hL x (by simp [hx])
  exact key _ fun x hx => by
    simp only [tab5, List.mem_map] at hx
    obtain ⟨q, -, rfl⟩ := hx
    rfl

/-- `Fser yP` with the factors from a table. -/
def FserT5 (N : ℕ) (T : List ((ℤ × ℤ) × Array (ZMod P))) (e : List (ℤ × ℤ)) : Array (ZMod P) :=
  e.foldl (fun acc p => mulT acc (look5 N T p) N) (one N)

theorem FserT5_eq (N : ℕ) (e : List (ℤ × ℤ)) : FserT5 N (tab5 N) e = Fser yP e N := by
  simp only [FserT5, Fser, look5_tab]

/-- The fast check: 1 331 left halves (`j = -3..-1`) against 14 641 right halves (`j = 0..3`). -/
def check5 (N : ℕ) : Bool :=
  let T := tab5 N
  let LA := (cube5 3).map fun e => (e.sum, FserT5 N T (js₁.zip e))
  let LB := (cube5 4).map fun e => (e.sum, FserT5 N T (js₂.zip e))
  LA.all fun a => LB.all fun b => a.1 + b.1 != 1 || dot a.2 b.2 N != 0

theorem length_of_mem_cube5 {n : ℕ} {e : List ℤ} (h : e ∈ cube5 n) : e.length = n := by
  induction n generalizing e with
  | zero => simp [cube5] at h; simp [h]
  | succ n ih =>
    simp only [cube5, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, -, t, ht, rfl⟩ := h
    simp [ih ht]

theorem split_of_mem_cube5 (m n : ℕ) {e : List ℤ} (h : e ∈ cube5 (m + n)) :
    ∃ e₁ ∈ cube5 m, ∃ e₂ ∈ cube5 n, e = e₁ ++ e₂ := by
  induction m generalizing e with
  | zero => exact ⟨[], by simp [cube5], e, by simpa using h, rfl⟩
  | succ m ih =>
    rw [Nat.succ_add] at h
    simp only [cube5, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, hx, t, ht, rfl⟩ := h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := ih ht
    refine ⟨x :: e₁, ?_, e₂, h₂, rfl⟩
    simp only [cube5, List.mem_flatMap, List.mem_map]
    exact ⟨x, hx, e₁, h₁, rfl⟩

theorem ne_zero_of_check5 (N : ℕ) (hc : check5 N = true) (e : List ℤ) (he : e ∈ Theta5) :
    (Fser yP (js.zip e) N).getD N 0 ≠ 0 := by
  simp only [Theta5, List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨hcube, hsum⟩ := he
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := split_of_mem_cube5 3 4 hcube
  have hz : js.zip (e₁ ++ e₂) = js₁.zip e₁ ++ js₂.zip e₂ :=
    show List.zip (js₁ ++ js₂) (e₁ ++ e₂) = _ from
      List.zip_append (by simp [js₁, length_of_mem_cube5 h₁])
  rw [hz, ← FserT5_eq]
  show ((js₁.zip e₁ ++ js₂.zip e₂).foldl (fun acc p => mulT acc (look5 N (tab5 N) p) N)
    (one N)).getD N 0 ≠ 0
  rw [foldl_append_getD]
  have := List.all_eq_true.mp (List.all_eq_true.mp hc _
    (List.mem_map_of_mem (f := fun e => (e.sum, FserT5 N (tab5 N) (js₁.zip e))) h₁)) _
    (List.mem_map_of_mem (f := fun e => (e.sum, FserT5 N (tab5 N) (js₂.zip e))) h₂)
  rw [List.sum_append] at hsum
  simpa [hsum, FserT5] using this

theorem cert_of_check (N : ℕ) (hc : check5 N = true) :
    ∀ e ∈ Theta5, ¬ Equi (fun r : Fin 125 => (Dist5 N e).coeff ((r : ℕ) : ZMod 125)) := by
  intro e he
  apply not_equi_of_ev _ g g_pow g_unit
  rw [← phi_eval, phi_Dist5]
  exact ne_zero_of_check5 N hc e he

end Crank.K125.Prod5
