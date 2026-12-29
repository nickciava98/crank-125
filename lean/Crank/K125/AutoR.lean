import Crank.K125.AutoK
import Crank.K125.AutoR0
import Crank.K125.AutoR1
import Crank.K125.AutoR2
import Crank.K125.AutoR3
import Crank.K125.AutoR4
import Crank.K125.AutoR5
import Crank.K125.AutoR6
import Crank.K125.AutoR7
import Crank.K125.AutoR8
/-! # K125: no additive automaton with at most 3 states, read from the right, is equidistributed mod 5 on `E_124`

The statistic read from the right of `w` is `stat δ a f w.reverse`. Same reduction as `Crank.K125.AutoK`
(coboundary classes), with the transposed programme `CrankFast.totalR` (`AutoRDefs.totalR_eq`); nine
`native_decide` checks in `AutoR0..8`. -/
namespace Crank.K125.AutoK
open Crank Crank.K125 Fin.CommRing

theorem checkL3R_append (N : ℕ) (l₁ l₂ : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3)) :
    CrankFast.checkL3R N (l₁ ++ l₂) = (CrankFast.checkL3R N l₁ && CrankFast.checkL3R N l₂) := List.all_append

theorem checkR_drop (N i : ℕ) (l : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3)) :
    CrankFast.checkL3R N (l.drop (81 * i)) =
      (CrankFast.checkL3R N ((l.drop (81 * i)).take 81) && CrankFast.checkL3R N (l.drop (81 * (i + 1)))) := by
  conv_lhs => rw [← List.take_append_drop 81 (l.drop (81 * i))]
  rw [checkL3R_append, List.drop_drop]
  congr 3

theorem checkR_true : CrankFast.checkL3R 124 CrankFast.deltas3 = true := by
  have h0 : CrankFast.deltas3 = CrankFast.deltas3.drop (81 * 0) := rfl
  have h9 : CrankFast.deltas3.drop (81 * (8 + 1)) = [] := List.drop_eq_nil_of_le (by rw [length_deltas3])
  rw [h0, checkR_drop, checkR_drop, checkR_drop, checkR_drop, checkR_drop, checkR_drop, checkR_drop, checkR_drop,
    checkR_drop, h9]
  simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, List.drop_zero, rpart0, rpart1, rpart2, rpart3, rpart4,
    rpart5, rpart6, rpart7, rpart8]
  rfl

theorem ne_zero_of_checkR (δ : Fin 3 → Fin 2 → Fin 3) (r : Fin 3 → Fin 2 → ZMod 5)
    (hr : CrankFast.isRep δ r = true) (f : Fin 3 → ZMod 5) :
    chi (f 0) * CrankFast.totalRP δ (fun q l => chi (r q l)) (bv 0) 124 +
      chi (f 1) * CrankFast.totalRP δ (fun q l => chi (r q l)) (bv 1) 124 +
      chi (f 2) * CrankFast.totalRP δ (fun q l => chi (r q l)) (bv 2) 124 ≠ 0 := by
  have h := List.all_eq_true.mp checkR_true _ (mem_deltas3 (δ 0 0, δ 0 1, δ 1 0, δ 1 1, δ 2 0, δ 2 1))
  simp only [CrankFast.checkD3R, List.all_eq_true, CrankFast.F5, List.mem_finRange, forall_const,
    Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  simp only [ev3_eq] at h
  have := h (r 0 0) (r 0 1) (r 1 0) (r 1 1) (r 2 0) (r 2 1)
  rw [mk3_eta (α := Fin 5) r, mk3_eta δ] at this
  rcases this with h0 | h1
  · rw [hr] at h0; exact absurd h0 (by decide)
  · have := h1 (f 0) (f 1) (f 2)
    simpa only [zt_eq] using this

/-- **No additive automaton with at most 3 states, read from the right, is equidistributed mod 5 on
`E_124`.** -/
theorem auto3R_cert (δ : Fin 3 → Fin 2 → Fin 3) (a : Fin 3 → Fin 2 → ZMod 5) (f : Fin 3 → ZMod 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (stat δ a f w.reverse).val = r)).length : ℤ)) := by
  apply not_equi_of_ev _ zeta zeta_pow zeta_unit
  rw [ev_count]
  obtain ⟨p, hrep⟩ := exists_rep δ a
  set h := hvec p.1 p.2
  set r : Fin 3 → Fin 2 → ZMod 5 := CrankFast.cob δ a h with hr_def
  have har : ∀ q l, a q l = r q l + (h (δ q l) - h q) := by
    intro q l
    have e : r q l = a q l - (h (δ q l) - h q) := rfl
    rw [e]; ring
  have hs : ∀ w : List ℕ, chi (stat δ a f w.reverse) = chi (-h 0) * chi (stat δ r (f + h) w.reverse) := by
    intro w
    simp only [stat]
    rw [statFrom_cob δ a r f h har 0 w.reverse, ← chi_add]
    congr 1; ring
  simp only [hs]
  rw [List.sum_map_mul_left]
  have hX : (Auto.E124.map fun w => chi (stat δ r (f + h) w.reverse)).sum ≠ 0 := by
    simp only [stat, chi_statFrom]
    have hl : ∀ w : List ℕ, wt δ (fun q l => chi (r q l)) (fun q => chi ((f + h) q)) 0 w.reverse =
        ∑ j, chi ((f + h) j) * wt δ (fun q l => chi (r q l)) (bv j) 0 w.reverse := fun w => wt_lin _ _ _ 0 _
    simp only [hl, Fin.sum_univ_three]
    rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left,
      List.sum_map_mul_left, Auto.E124, ← totalR_eq, ← totalR_eq, ← totalR_eq]
    exact ne_zero_of_checkR δ r hrep (f + h)
  intro H
  apply hX
  calc _ = chi (h 0 + -h 0) * (Auto.E124.map fun w => chi (stat δ r (f + h) w.reverse)).sum := by
        simp [chi]
    _ = chi (h 0) * (chi (-h 0) * (Auto.E124.map fun w => chi (stat δ r (f + h) w.reverse)).sum) := by
        rw [chi_add, mul_assoc]
    _ = 0 := by rw [H, mul_zero]

/-- Sanity control at `n = 9`, read from the right (independent Python count, `scripts/k33/ref3.py R 9`). -/
theorem zerosR_nine : CrankFast.zeros3R 9 CrankFast.deltas3 = 182 := by native_decide

end Crank.K125.AutoK
