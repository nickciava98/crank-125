import Crank.K125.AutoC0
import Crank.K125.AutoC1
import Crank.K125.AutoC2
/-! # K125: no additive automaton with at most 2 states is equidistributed mod 5 on `E_124`

For every transition table `δ`, transition weights `a` and final weights `f` (mod 5), the character
sum `∑_{w ∈ E_124} ζ^stat(w)` in `ZMod P` is nonzero, hence the statistic is not equidistributed
mod 5 on `E_124`. Definitions and the correctness of the dynamic
programme are in `Crank.K125.AutoDefs`; the three `native_decide` checks in `AutoC0..2`. -/
namespace Crank.K125.Auto
open Crank Crank.K125

theorem check_true : checkL 124 deltas = true := by
  have e : deltas = deltas.take 6 ++ ((deltas.drop 6).take 5 ++ (deltas.drop 6).drop 5) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [e, checkL_append, checkL_append, part0, part1, part2]
  rfl

theorem ne_zero_of_check (hc : checkL 124 deltas = true) (δ : Fin 2 → Fin 2 → Fin 2)
    (a : Fin 2 → Fin 2 → ZMod 5) (f : Fin 2 → ZMod 5) :
    chi (f 0) * total δ (fun q l => chi (a q l)) ev0 124 +
      chi (f 1) * total δ (fun q l => chi (a q l)) ev1 124 ≠ 0 := by
  have h := List.all_eq_true.mp hc _ (mem_deltas (δ 0 0, δ 0 1, δ 1 0, δ 1 1))
  simp only [checkD, List.all_eq_true, mem_F5, forall_const, bne_iff_ne, ne_eq] at h
  have := h (a 0 0) (a 0 1) (a 1 0) (a 1 1) (f 0) (f 1)
  rwa [mkF_eta, mkF_eta] at this

/-- **No additive automaton with at most 2 states is equidistributed mod 5 on `E_124`.** -/
theorem auto_cert (δ : Fin 2 → Fin 2 → Fin 2) (a : Fin 2 → Fin 2 → ZMod 5) (f : Fin 2 → ZMod 5) :
    ¬ Equi (fun r : Fin 5 => ((E124.filter (fun w => (stat δ a f w).val = r)).length : ℤ)) := by
  apply not_equi_of_ev _ zeta zeta_pow zeta_unit
  rw [ev_count]
  simp only [stat, chi_statFrom]
  rw [sum_lin, E124, ← total_eq, ← total_eq]
  exact ne_zero_of_check check_true δ a f

/-- Sanity control at `n = 9` (Python: 500 equidistributed `(a, f)` for this `δ`). -/
theorem zeros_nine : zeros (mkF 1 1 1 0) 9 = 500 := by native_decide

end Crank.K125.Auto
