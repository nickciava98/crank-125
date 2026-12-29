import Crank.K125.AutoKDefs
import Crank.K125.AutoK0
import Crank.K125.AutoK1
import Crank.K125.AutoK2
import Crank.K125.AutoK3
import Crank.K125.AutoK4
import Crank.K125.AutoK5
import Crank.K125.AutoK6
import Crank.K125.AutoK7
import Crank.K125.AutoK8
/-! # K125: no additive automaton with at most 3 states is equidistributed mod 5 on `E_124`

For every transition table `δ : Fin 3 → Fin 2 → Fin 3`, transition weights `a` and final weights `f` mod 5, the
statistic is not equidistributed mod 5 on `E_124` (`auto3_cert`). An automaton with fewer states is one with three
states and unreachable extra states, so this contains `Crank.K125.Auto.auto_cert`.

The checker `CrankFast.checkL3` runs the dynamic programme only on the weight tables `a` with the least code in
their coboundary class `a + dh` (`CrankFast.isRep`): by `statFrom_cob` the class of `a` and the shift `f ↦ f + h`
change the character sum by a unit. The nine `native_decide` checks (81 tables each) are in `AutoK0..8`; the
programme is compiled to native code (`CrankFast`, `precompileModules`). -/
namespace Crank.K125.AutoK
open Crank Crank.K125 Fin.CommRing

abbrev P : ℕ := CrankFast.P

/-- `ζ = 2^((P-1)/5)`, of order 5 in `Fin P`. -/
def zeta : Fin P := 2600993

theorem zeta_pow : zeta ^ 5 = 1 := by decide

theorem zeta_unit : IsUnit (zeta - 1) := isUnit_iff_exists_inv.mpr ⟨1161671063, by decide⟩

/-- The character `r ↦ ζ^r` of `ZMod 5`. -/
def chi (x : ZMod 5) : Fin P := zeta ^ x.val

theorem pow_mod5 (n : ℕ) : zeta ^ (n % 5) = zeta ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 5, pow_add, pow_mul, zeta_pow, one_pow, mul_one]

theorem chi_add (x y : ZMod 5) : chi (x + y) = chi x * chi y := by
  simp only [chi, ZMod.val_add, pow_mod5, pow_add]

theorem chi_ne_zero (x : ZMod 5) : chi x ≠ 0 := by
  intro h
  have := congrArg (· * chi (-x)) h
  simp only [← chi_add, add_neg_cancel, zero_mul] at this
  exact absurd this (by decide)

theorem zt_eq (x : ZMod 5) : CrankFast.zt x = chi x := by fin_cases x <;> decide

theorem chi_statFrom {s : ℕ} (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (a : Fin (s + 1) → Fin 2 → ZMod 5)
    (f : Fin (s + 1) → ZMod 5) : ∀ (q : Fin (s + 1)) (w : List ℕ),
      chi (statFrom δ a f q w) = wt δ (fun q l => chi (a q l)) (fun q => chi (f q)) q w
  | q, [] => rfl
  | q, x :: w => by rw [statFrom, wt, chi_add, chi_statFrom δ a f _ w]

theorem ev_count (g : List ℕ → ZMod 5) : ∀ L : List (List ℕ),
    ev (fun r : Fin 5 => ((L.filter (fun w => (g w).val = r)).length : ℤ)) zeta = (L.map fun w => chi (g w)).sum
  | [] => by simp [ev]
  | x :: L => by
    rw [List.map_cons, List.sum_cons, ← ev_count g L]
    have hx : chi (g x) = ∑ r : Fin 5, (if (g x).val = r then 1 else 0 : Fin P) * zeta ^ (r : ℕ) := by
      rw [Finset.sum_eq_single (⟨(g x).val, ZMod.val_lt _⟩ : Fin 5)]
      · simp [chi]
      · intro b _ hb
        rw [ite_cond_eq_false _ _ (eq_false fun h => hb (Fin.ext h.symm)), zero_mul]
      · simp
    rw [hx, ev, ev, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : (g x).val = r <;> simp [List.filter_cons, h] <;> ring

/-! ## Coboundary classes -/

/-- The shift vector `(0, h₁, h₂)` used by `CrankFast.isRep`. -/
def hvec (h1 h2 : ZMod 5) : Fin 3 → ZMod 5 := fun q => if q = 0 then 0 else if q = 1 then h1 else h2

theorem cob_cob (δ : Fin 3 → Fin 2 → Fin 3) (a : Fin 3 → Fin 2 → ZMod 5) (h h' : Fin 3 → ZMod 5) :
    CrankFast.cob δ (CrankFast.cob δ a h) h' = CrankFast.cob δ a (h + h') := by
  funext q l
  change a q l - (h (δ q l) - h q) - (h' (δ q l) - h' q) = a q l - ((h + h') (δ q l) - (h + h') q)
  simp only [Pi.add_apply]; ring

theorem hvec_add (h1 h2 h1' h2' : ZMod 5) : hvec h1 h2 + hvec h1' h2' = hvec (h1 + h1') (h2 + h2') := by
  funext q; fin_cases q <;> simp [hvec]

theorem isRep_iff (δ : Fin 3 → Fin 2 → Fin 3) (b : Fin 3 → Fin 2 → ZMod 5) :
    CrankFast.isRep δ b = true ↔ ∀ h1 h2 : ZMod 5, CrankFast.enc b ≤ CrankFast.enc (CrankFast.cob δ b (hvec h1 h2)) := by
  simp only [CrankFast.isRep, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro H h1 h2; exact H h1 (List.mem_finRange _) h2 (List.mem_finRange _)
  · intro H h1 _ h2 _; exact H h1 h2

/-- Every weight table has a representative of least code in its coboundary class. -/
theorem exists_rep (δ : Fin 3 → Fin 2 → Fin 3) (a : Fin 3 → Fin 2 → ZMod 5) :
    ∃ p : ZMod 5 × ZMod 5, CrankFast.isRep δ (CrankFast.cob δ a (hvec p.1 p.2)) = true := by
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ
    (fun p : ZMod 5 × ZMod 5 => CrankFast.enc (CrankFast.cob δ a (hvec p.1 p.2))) Finset.univ_nonempty
  refine ⟨p, (isRep_iff δ _).mpr fun h1 h2 => ?_⟩
  rw [cob_cob, hvec_add]
  exact hp (p.1 + h1, p.2 + h2) (Finset.mem_univ _)

/-! ## The checker -/

theorem mk3_eta {α : Type} (g : Fin 3 → Fin 2 → α) :
    CrankFast.mk3 (g 0 0) (g 0 1) (g 1 0) (g 1 1) (g 2 0) (g 2 1) = g := by
  funext q l; fin_cases q <;> fin_cases l <;> rfl

theorem mem_deltas3 (d : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) : d ∈ CrankFast.deltas3 := by
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := d
  simp only [CrankFast.deltas3, CrankFast.F3, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨d0, d1, d2, d3, d4, d5, rfl⟩

theorem checkL3_append (N : ℕ) (l₁ l₂ : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3)) :
    CrankFast.checkL3 N (l₁ ++ l₂) = (CrankFast.checkL3 N l₁ && CrankFast.checkL3 N l₂) := List.all_append

theorem length_deltas3 : CrankFast.deltas3.length = 729 := by
  simp [CrankFast.deltas3, CrankFast.F3, List.length_flatMap]

theorem check_drop (N i : ℕ) (l : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3)) :
    CrankFast.checkL3 N (l.drop (81 * i)) =
      (CrankFast.checkL3 N ((l.drop (81 * i)).take 81) && CrankFast.checkL3 N (l.drop (81 * (i + 1)))) := by
  conv_lhs => rw [← List.take_append_drop 81 (l.drop (81 * i))]
  rw [checkL3_append, List.drop_drop]
  congr 3

theorem check_true : CrankFast.checkL3 124 CrankFast.deltas3 = true := by
  have h0 : CrankFast.deltas3 = CrankFast.deltas3.drop (81 * 0) := rfl
  have h9 : CrankFast.deltas3.drop (81 * (8 + 1)) = [] := List.drop_eq_nil_of_le (by rw [length_deltas3])
  rw [h0, check_drop, check_drop, check_drop, check_drop, check_drop, check_drop, check_drop, check_drop,
    check_drop, h9]
  simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, List.drop_zero, cpart0, cpart1, cpart2, cpart3, cpart4, cpart5, cpart6, cpart7, cpart8]
  rfl

/-- What the checker says about one representative `r`: the sum is nonzero for every `f`. -/
theorem ne_zero_of_check (δ : Fin 3 → Fin 2 → Fin 3) (r : Fin 3 → Fin 2 → ZMod 5)
    (hr : CrankFast.isRep δ r = true) (f : Fin 3 → ZMod 5) :
    chi (f 0) * CrankFast.totalP δ (fun q l => chi (r q l)) (bv 0) 124 +
      chi (f 1) * CrankFast.totalP δ (fun q l => chi (r q l)) (bv 1) 124 +
      chi (f 2) * CrankFast.totalP δ (fun q l => chi (r q l)) (bv 2) 124 ≠ 0 := by
  have h := List.all_eq_true.mp check_true _ (mem_deltas3 (δ 0 0, δ 0 1, δ 1 0, δ 1 1, δ 2 0, δ 2 1))
  simp only [CrankFast.checkD3, List.all_eq_true, CrankFast.F5, List.mem_finRange, forall_const,
    Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  simp only [ev3_eq] at h
  have := h (r 0 0) (r 0 1) (r 1 0) (r 1 1) (r 2 0) (r 2 1)
  rw [mk3_eta (α := Fin 5) r, mk3_eta δ] at this
  rcases this with h0 | h1
  · rw [hr] at h0; exact absurd h0 (by decide)
  · have := h1 (f 0) (f 1) (f 2)
    simpa only [zt_eq] using this

/-- **No additive automaton with at most 3 states is equidistributed mod 5 on `E_124`.** -/
theorem auto3_cert (δ : Fin 3 → Fin 2 → Fin 3) (a : Fin 3 → Fin 2 → ZMod 5) (f : Fin 3 → ZMod 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (stat δ a f w).val = r)).length : ℤ)) := by
  apply not_equi_of_ev _ zeta zeta_pow zeta_unit
  rw [ev_count]
  obtain ⟨p, hrep⟩ := exists_rep δ a
  set h := hvec p.1 p.2
  set r : Fin 3 → Fin 2 → ZMod 5 := CrankFast.cob δ a h with hr_def
  have har : ∀ q l, a q l = r q l + (h (δ q l) - h q) := by
    intro q l
    have e : r q l = a q l - (h (δ q l) - h q) := rfl
    rw [e]; ring
  have hs : ∀ w, chi (stat δ a f w) = chi (-h 0) * chi (stat δ r (f + h) w) := by
    intro w
    simp only [stat]
    rw [statFrom_cob δ a r f h har 0 w, ← chi_add]
    congr 1; ring
  simp only [hs]
  rw [List.sum_map_mul_left]
  have hX : (Auto.E124.map fun w => chi (stat δ r (f + h) w)).sum ≠ 0 := by
    simp only [stat, chi_statFrom]
    have hl : ∀ w, wt δ (fun q l => chi (r q l)) (fun q => chi ((f + h) q)) 0 w =
        ∑ j, chi ((f + h) j) * wt δ (fun q l => chi (r q l)) (bv j) 0 w := fun w => wt_lin _ _ _ 0 w
    simp only [hl, Fin.sum_univ_three]
    rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left,
      List.sum_map_mul_left, Auto.E124, ← total_eq, ← total_eq, ← total_eq]
    exact ne_zero_of_check δ r hrep (f + h)
  intro H
  apply hX
  calc _ = chi (h 0 + -h 0) * (Auto.E124.map fun w => chi (stat δ r (f + h) w)).sum := by
        simp [chi]
    _ = chi (h 0) * (chi (-h 0) * (Auto.E124.map fun w => chi (stat δ r (f + h) w)).sum) := by
        rw [chi_add, mul_assoc]
    _ = 0 := by rw [H, mul_zero]

/-- Sanity control at `n = 9`: 172 of the 729 tables have an equidistributed `(a, f)`
(independent Python count with exact laws, `scripts/k33/ref3.py`). -/
theorem zeros_nine : CrankFast.zeros3 9 CrankFast.deltas3 = 172 := by native_decide

end Crank.K125.AutoK
