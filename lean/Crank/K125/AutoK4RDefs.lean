import Crank.K125.AutoK4Defs
import Crank.K125.AutoRDefs
import CrankFast.AutoK4R
/-! # K125, automata with 4 states read from the right: the reductions behind `CrankFast.checkD4R`

The same four reductions as `AutoK4Defs` (they hold word by word, hence on the reversed words), with the transposed
programme `CrankFast.totalR` (correctness `totalR_eq`). The theorem `auto4R_cert` is in `Auto4R`. -/
namespace Crank.K125.AutoK4
open Crank Crank.K125 Crank.K125.AutoK Fin.CommRing

theorem check_repR (δ : Fin 4 → Fin 2 → Fin 4) (hc : CrankFast.checkD4R 124 (dcode δ) = true)
    (hn : CrankFast.normal δ = true) (r : Fin 4 → Fin 2 → ZMod 5) (hz : ∀ q l, zbit δ q l = true → r q l = 0)
    (h1 : CrankFast.firstOne [r 0 0, r 0 1, r 1 0, r 1 1, r 2 0, r 2 1, r 3 0, r 3 1] = true) :
    CrankFast.checkA4R 124 δ r = true := by
  simp only [CrankFast.checkD4R, dOf_dcode, hn, Bool.not_true, Bool.false_or, List.all_eq_true] at hc
  have hm : ∀ q l, (CrankFast.zmask δ / 2 ^ (2 * q.val + l.val)) % 2 = 1 → r q l = 0 := fun q l hb =>
    hz q l (by simp [zbit, hb])
  have := hc (r 0 0) (mem_digs _ 0 _ (hm 0 0)) (r 0 1) (mem_digs _ 1 _ (hm 0 1)) (r 1 0) (mem_digs _ 2 _ (hm 1 0))
    (r 1 1) (mem_digs _ 3 _ (hm 1 1)) (r 2 0) (mem_digs _ 4 _ (hm 2 0)) (r 2 1) (mem_digs _ 5 _ (hm 2 1))
    (r 3 0) (mem_digs _ 6 _ (hm 3 0)) (r 3 1) (mem_digs _ 7 _ (hm 3 1))
  rw [h1, mk8_eta (α := Fin 5) r] at this
  simpa using this

theorem ne_zero_of_checkA4R (δ : Fin 4 → Fin 2 → Fin 4) (r : Fin 4 → Fin 2 → ZMod 5)
    (h : CrankFast.checkA4R 124 δ r = true) (f : Fin 4 → ZMod 5) :
    (Auto.E124.map fun w => chi (stat δ r f w.reverse)).sum ≠ 0 := by
  simp only [stat, chi_statFrom]
  have hl : ∀ w : List ℕ, wt δ (fun q l => chi (r q l)) (fun q => chi (f q)) 0 w.reverse =
      ∑ j, chi (f j) * wt δ (fun q l => chi (r q l)) (bv j) 0 w.reverse := fun w => wt_lin _ _ _ 0 _
  simp only [hl, Fin.sum_univ_four]
  rw [List.sum_map_add, List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left,
    List.sum_map_mul_left, List.sum_map_mul_left, Auto.E124, ← totalR_eq, ← totalR_eq, ← totalR_eq, ← totalR_eq]
  simp only [CrankFast.checkA4R, List.all_eq_true, CrankFast.F5, List.mem_finRange, forall_const,
    bne_iff_ne, ne_eq, ev4_eq] at h
  have := h (f 0) (f 1) (f 2) (f 3)
  simpa only [zt_eq] using this

/-- **The reduction with the checker, read from the right.** -/
theorem auto4R_of_check (hcheck : ∀ c < 65536, CrankFast.checkD4R 124 c = true)
    (δ : Fin 4 → Fin 2 → Fin 4) (a : Fin 4 → Fin 2 → ZMod 5) (f : Fin 4 → ZMod 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (stat δ a f w.reverse).val = r)).length : ℤ)) :=
  auto4_gen List.reverse
    (fun δ hn r hz h1 f => ne_zero_of_checkA4R δ r (check_repR δ (hcheck _ (dcode_lt δ)) hn r hz h1) f) δ a f

end Crank.K125.AutoK4
