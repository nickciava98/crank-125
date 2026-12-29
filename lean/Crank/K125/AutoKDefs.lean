import Crank.K125.AutoDefs
import CrankFast.AutoK
/-! # K125, automata with `s + 1` states: correctness of the precompiled dynamic programme

The programme `CrankFast.total` (generic in the coefficients, compiled to native code) computes
`∑_{w ∈ E_N} wt 0 w` for an automaton with `s + 1` states, over any commutative ring (`total_eq`).
The sets of words and their recursions are those of `Crank.K125.Auto` (they do not depend on the
automaton). The coboundary reduction (`statFrom_cob`) and the certificate for three states are in
`Crank.K125.AutoK`. -/
namespace Crank.K125.AutoK
open Crank Crank.K125

/-! ## The automaton and its statistic -/

section Stat
variable {s : ℕ}

theorem li_one : CrankFast.li 1 = 0 := rfl
theorem li_two : CrankFast.li 2 = 1 := rfl

/-- The statistic read from state `q`: transition weights along the run, final weight at the end. -/
def statFrom (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (a : Fin (s + 1) → Fin 2 → ZMod 5)
    (f : Fin (s + 1) → ZMod 5) : Fin (s + 1) → List ℕ → ZMod 5
  | q, [] => f q
  | q, x :: w => a q (CrankFast.li x) + statFrom δ a f (δ q (CrankFast.li x)) w

/-- The statistic of the automaton `(δ, a, f)` with start state 0. -/
def stat (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (a : Fin (s + 1) → Fin 2 → ZMod 5)
    (f : Fin (s + 1) → ZMod 5) (w : List ℕ) : ZMod 5 :=
  statFrom δ a f 0 w

/-- **Coboundaries.** If `a = r + dh`, `(dh)(q, l) = h (δ q l) - h q`, the statistic of `(a, f)` read from
`q` is that of `(r, f + h)` minus `h q`. -/
theorem statFrom_cob (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (a r : Fin (s + 1) → Fin 2 → ZMod 5)
    (f h : Fin (s + 1) → ZMod 5) (har : ∀ q l, a q l = r q l + (h (δ q l) - h q)) :
    ∀ (q : Fin (s + 1)) (w : List ℕ), statFrom δ a f q w = statFrom δ r (f + h) q w - h q
  | q, [] => by simp [statFrom]
  | q, x :: w => by
    rw [statFrom, statFrom, statFrom_cob δ a r f h har _ w, har]; ring

end Stat

/-! ## Weights in a commutative ring -/

section Ring
variable {R : Type} [CommRing R] {s : ℕ}
variable (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (y : Fin (s + 1) → Fin 2 → R) (fv : Fin (s + 1) → R)

/-- Weight of a word read from state `q`: product of `y` along the run, times `fv` of the last state. -/
def wt : Fin (s + 1) → List ℕ → R
  | q, [] => fv q
  | q, x :: w => y q (CrankFast.li x) * wt (δ q (CrankFast.li x)) w

theorem wt_append : ∀ (q : Fin (s + 1)) (u v : List ℕ),
    wt δ y fv q (u ++ v) = CrankFast.prodW δ y q u * wt δ y fv (CrankFast.runW δ q u) v
  | q, [], v => by simp [CrankFast.prodW, CrankFast.runW]
  | q, x :: u, v => by
    simp only [List.cons_append, wt, CrankFast.prodW, CrankFast.runW, wt_append _ u v, mul_assoc]

/-- The basis vector `e_j`. -/
def bv (j : Fin (s + 1)) : Fin (s + 1) → R := fun q => if q = j then 1 else 0

theorem wt_lin : ∀ (q : Fin (s + 1)) (w : List ℕ),
    wt δ y fv q w = ∑ j, fv j * wt δ y (bv j) q w
  | q, [] => by simp [wt, bv]
  | q, x :: w => by
    rw [wt, wt_lin _ w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wt]; ring

omit [CommRing R] in
theorem pick_mkV (g : Fin (s + 1) → R) (q : Fin (s + 1)) : CrankFast.pick (CrankFast.mkV g) q = g q := by
  simp [CrankFast.pick, CrankFast.mkV]

omit [CommRing R] in
theorem mkV_congr {g g' : Fin (s + 1) → R} (h : ∀ q, g q = g' q) : CrankFast.mkV g = CrankFast.mkV g' := by
  rw [funext h]

/-! ## All words -/

/-- `S_n(q) = ∑_{w ∈ W_n} wt q w`. -/
def SWs (q : Fin (s + 1)) (n : ℕ) : R := ((wordsOf n).map (wt δ y fv q)).sum

theorem SWs_zero (q : Fin (s + 1)) : SWs δ y fv q 0 = fv q := by simp [SWs, wordsOf, wt]

theorem SWs_one (q : Fin (s + 1)) : SWs δ y fv q 1 = y q 0 * fv (δ q 0) := by
  simp [SWs, wordsOf, wt, li_one]

theorem SWs_succ_succ (q : Fin (s + 1)) (n : ℕ) :
    SWs δ y fv q (n + 2) = y q 0 * SWs δ y fv (δ q 0) (n + 1) + y q 1 * SWs δ y fv (δ q 1) n := by
  simp [SWs, wordsOf, List.map_map, Function.comp_def, wt, li_one, li_two, List.sum_map_mul_left]

theorem swIter_spec : ∀ n, CrankFast.swIter δ y fv n =
    (CrankFast.mkV fun q => SWs δ y fv q n, CrankFast.mkV fun q => SWs δ y fv q (n + 1))
  | 0 => by
    simp only [CrankFast.swIter, Nat.zero_add]
    exact Prod.ext (mkV_congr fun q => (SWs_zero δ y fv q).symm) (mkV_congr fun q => (SWs_one δ y fv q).symm)
  | n + 1 => by
    rw [CrankFast.swIter, swIter_spec n]
    simp only [pick_mkV]
    exact Prod.ext rfl (mkV_congr fun q => (SWs_succ_succ δ y fv q n).symm)

/-! ## Ordered words: sums over the sets of `Crank.K125.Auto` -/

/-- `∑_{w ∈ B(m, n)} wt q w`. -/
def BS (q : Fin (s + 1)) (m n : ℕ) : R := ∑ w ∈ Auto.Bset m n, wt δ y fv q w

/-- `∑_{w ∈ O_n} wt q w`. -/
def OS (q : Fin (s + 1)) (n : ℕ) : R := ∑ w ∈ Auto.Oset n, wt δ y fv q w

theorem BS_succ (q : Fin (s + 1)) (m n : ℕ) : BS δ y fv q m n = BS δ y fv q (m + 1) n +
    (if m + 2 ≤ n then CrankFast.prodW δ y q (CrankFast.pre m) *
      BS δ y fv (CrankFast.runW δ q (CrankFast.pre m)) m (n - (m + 2)) else 0) := by
  split_ifs with h
  · rw [BS, Auto.Bset_split h, Finset.sum_union (Auto.Bset_disj m n), Finset.sum_map, BS, BS, Finset.mul_sum]
    simp only [Auto.preEmb_apply]
    exact congrArg _ (Finset.sum_congr rfl fun v _ => wt_append δ y fv q (Auto.pre m) v)
  · rw [BS, Auto.Bset_eq_succ h, BS, add_zero]

theorem BS_top (q : Fin (s + 1)) {m n : ℕ} (h : n < m + 2) :
    BS δ y fv q m n = if n = 0 then fv q else 0 := by
  rw [BS, Auto.Bset_top h]
  split_ifs <;> simp [wt]

theorem OS_zero (q : Fin (s + 1)) : OS δ y fv q 0 = BS δ y fv q 0 0 := by rw [OS, BS, Auto.Oset_zero]

theorem OS_succ (q : Fin (s + 1)) (n : ℕ) :
    OS δ y fv q (n + 1) = BS δ y fv q 0 (n + 1) + y q 0 * OS δ y fv (δ q 0) n := by
  rw [OS, Auto.Oset_succ, Finset.sum_union (Auto.Oset_disj n), Finset.sum_map, BS, OS, Finset.mul_sum]
  simp only [Auto.oneEmb_apply, wt, li_one]

/-! ## Correctness of the arrays -/

theorem build_eq {α : Type} (F : Array α → α) : ∀ k, CrankFast.build F k = Auto.build F k
  | 0 => rfl
  | k + 1 => by rw [CrankFast.build, Auto.build, build_eq F k]

theorem rowTop_spec (N n : ℕ) (hn : n ≤ N) :
    (CrankFast.rowTop fv N).getD n CrankFast.zeroV = CrankFast.mkV fun q => BS δ y fv q (N + 1) n := by
  rw [CrankFast.rowTop, build_eq, (Auto.build_spec CrankFast.zeroV _
    (fun i => if i = 0 then CrankFast.mkV fv else CrankFast.zeroV) (N + 1) (fun A _ _ => rfl) (N + 1)
    le_rfl).2 n (by omega)]
  simp only [BS_top δ y fv _ (show n < N + 1 + 2 by omega)]
  split_ifs <;> rfl

theorem rows_spec (N : ℕ) : ∀ k ≤ N + 1, ∀ n ≤ N,
    (CrankFast.rows δ y fv N k).getD n CrankFast.zeroV = CrankFast.mkV fun q => BS δ y fv q (N + 1 - k) n
  | 0, _, n, hn => rowTop_spec δ y fv N n hn
  | k + 1, hk, n, hn => by
    have hm : N + 1 - (k + 1) = N - k := by omega
    have hm1 : N + 1 - k = N - k + 1 := by omega
    have ih := rows_spec N k (by omega)
    rw [hm1] at ih
    rw [hm, CrankFast.rows, CrankFast.rowStep, build_eq]
    refine (Auto.build_spec CrankFast.zeroV _ (fun i => CrankFast.mkV fun q => BS δ y fv q (N - k) i) (N + 1)
      (fun A hA hi => ?_) (N + 1) le_rfl).2 n (by omega)
    simp only [CrankFast.rowF]
    rw [ih A.size (by omega)]
    split_ifs with h
    · rw [hi _ (by omega)]
      refine mkV_congr fun q => ?_
      rw [pick_mkV, pick_mkV, pick_mkV, BS_succ δ y fv q (N - k)]
      simp only [h, ↓reduceIte]
      simp [Vector.getElem_ofFn]
    · refine mkV_congr fun q => ?_
      rw [BS_succ δ y fv q (N - k)]
      simp [h]

theorem osIter_spec (N : ℕ) : ∀ n ≤ N,
    CrankFast.osIter δ y (CrankFast.rows δ y fv N (N + 1)) n = CrankFast.mkV fun q => OS δ y fv q n
  | 0, _ => by
    rw [CrankFast.osIter, rows_spec δ y fv N (N + 1) le_rfl 0 (Nat.zero_le _), Nat.sub_self]
    exact mkV_congr fun q => (OS_zero δ y fv q).symm
  | n + 1, hn => by
    rw [CrankFast.osIter, osIter_spec N n (by omega), rows_spec δ y fv N (N + 1) le_rfl (n + 1) hn,
      Nat.sub_self]
    refine mkV_congr fun q => ?_
    rw [pick_mkV, pick_mkV, OS_succ]

theorem sum_filter_split (g : List ℕ → R) (p : List ℕ → Bool) : ∀ L : List (List ℕ),
    (L.map g).sum = ((L.filter p).map g).sum + ((L.filter fun w => !p w).map g).sum
  | [] => by simp
  | x :: L => by
    rw [List.map_cons, List.sum_cons, sum_filter_split g p L]
    cases h : p x <;> simp [h] <;> ring

/-- **The programme is correct**: `total` is the sum of the weights over `E_N`. -/
theorem total_eq (N : ℕ) :
    CrankFast.total δ y fv N = (((wordsOf N).filter fun w => !ordered w).map (wt δ y fv 0)).sum := by
  have h := sum_filter_split (wt δ y fv 0) ordered (wordsOf N)
  have ho : OS δ y fv 0 N = (((wordsOf N).filter ordered).map (wt δ y fv 0)).sum := by
    rw [OS, ← List.sum_toFinset _ ((Auto.nodup_wordsOf N).filter _)]
    congr 1
    ext w
    simp [Auto.Oset, Auto.Wf]
  rw [CrankFast.total, swIter_spec, osIter_spec δ y fv N N le_rfl, pick_mkV, pick_mkV, ho]
  rw [SWs, h]
  ring

end Ring

instance : NeZero CrankFast.P := ⟨by decide⟩

open Fin.CommRing in
theorem ev3_eq : CrankFast.ev3 = bv (R := Fin CrankFast.P) := rfl

/-- The nine parts of `CrankFast.deltas3`, 81 tables each. -/
def part (i : ℕ) : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  (CrankFast.deltas3.drop (81 * i)).take 81

end Crank.K125.AutoK
