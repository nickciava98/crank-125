import Crank.K125.A6Ord
/-! # K125, automata with `s + 1` states: the check read from the right

The statistic read from the right is `stat (rev w)`. The prefilter needs no change (`cnt` already reads the reversed
words). The exact check counts the reversed ordered words with the blocks `B(m, n)` of `AutoDefs`, from the top row
down (`rowsRO_spec`), then the leading letters `1` (`osRO_spec`). -/
namespace Crank.K125.A6OrdR
open Crank Crank.K125 CrankFast Crank.K125.A6Count Crank.K125.A6Ord

section Counts
variable {s : ℕ} (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5)

theorem ind_append (u b : List ℕ) (p : Fin (s + 1)) (j : Fin 5) :
    (if runW δ 0 (u ++ b) = p ∧ csum δ c 0 (u ++ b) = j then (1 : Z) else 0) =
      ∑ q : Fin (s + 1), if runW δ q b = p then
        (if runW δ 0 u = q ∧ csum δ c 0 u = j - csum δ c q b then 1 else 0) else 0 := by
  rw [Finset.sum_eq_single (runW δ 0 u)]
  · rw [runW_append, csum_append]
    by_cases hp : runW δ (runW δ 0 u) b = p
    · simp only [hp, true_and, ↓reduceIte]
      congr 1
      exact propext ⟨fun h => eq_sub_of_add_eq h, fun h => by rw [h]; abel⟩
    · simp [hp]
  · intro q _ hq
    split_ifs with h1 h2 <;> first | rfl | exact absurd h2.1.symm hq
  · simp

/-- Reversed words of `B(m, n)` by final state and residue. -/
def FR (m n : ℕ) (p : Fin (s + 1)) (j : Fin 5) : Z :=
  ∑ w ∈ Auto.Bset m n, if runW δ 0 w.reverse = p ∧ csum δ c 0 w.reverse = j then 1 else 0

/-- Reversed ordered words of weight `n` by final state and residue. -/
def OR (n : ℕ) (p : Fin (s + 1)) (j : Fin 5) : Z :=
  ∑ w ∈ Auto.Oset n, if runW δ 0 w.reverse = p ∧ csum δ c 0 w.reverse = j then 1 else 0

theorem reverse_pre (m : ℕ) : (Auto.pre m).reverse = List.replicate m 1 ++ [2] := by
  simp [Auto.pre, List.reverse_replicate]

theorem FR_succ {m n : ℕ} (h : m + 2 ≤ n) (p : Fin (s + 1)) (j : Fin 5) :
    FR δ c m n p j = FR δ c (m + 1) n p j + ∑ q : Fin (s + 1),
      if runW δ q (List.replicate m 1 ++ [2]) = p then
        FR δ c m (n - (m + 2)) q (j - csum δ c q (List.replicate m 1 ++ [2])) else 0 := by
  rw [FR, Auto.Bset_split h, Finset.sum_union (Auto.Bset_disj m n), Finset.sum_map, ← FR]
  congr 1
  simp only [Auto.preEmb_apply, List.reverse_append, reverse_pre, ind_append]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

theorem FR_eq_succ {m n : ℕ} (h : ¬ m + 2 ≤ n) (p : Fin (s + 1)) (j : Fin 5) :
    FR δ c m n p j = FR δ c (m + 1) n p j := by
  rw [FR, Auto.Bset_eq_succ h, FR]

theorem FR_top {m n : ℕ} (h : n < m + 2) (p : Fin (s + 1)) (j : Fin 5) :
    FR δ c m n p j = if n = 0 then (if p = 0 ∧ j = 0 then 1 else 0) else 0 := by
  rw [FR, Auto.Bset_top h]
  split_ifs with h1 h2
  · rw [Finset.sum_singleton]; simp only [List.reverse_nil, runW, csum]; rw [if_pos ⟨h2.1.symm, h2.2.symm⟩]
  · rw [Finset.sum_singleton]; simp only [List.reverse_nil, runW, csum]
    rw [if_neg]; exact fun h' => h2 ⟨h'.1.symm, h'.2.symm⟩
  · exact Finset.sum_empty

theorem OR_zero (p : Fin (s + 1)) (j : Fin 5) : OR δ c 0 p j = FR δ c 0 0 p j := by
  rw [OR, FR, Auto.Oset_zero]

theorem OR_succ (n : ℕ) (p : Fin (s + 1)) (j : Fin 5) :
    OR δ c (n + 1) p j = FR δ c 0 (n + 1) p j +
      ∑ q : Fin (s + 1), if δ q 0 = p then OR δ c n q (j - c q 0) else 0 := by
  rw [OR, Auto.Oset_succ, Finset.sum_union (Auto.Oset_disj n), Finset.sum_map, ← FR]
  congr 1
  simp only [Auto.oneEmb_apply, List.reverse_cons, ind_append]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 : runW δ q [1] = δ q 0 := rfl
  have h2 : csum δ c q [1] = c q 0 := by show c q (li 1) + 0 = _; rw [add_zero]; rfl
  rw [h1, h2]
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

end Counts

section Prog
variable {s : ℕ} (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5)

theorem rowsRO_spec (N : ℕ) : ∀ m ≤ N + 1, (rowsRO δ c N m).size = N + 1 ∧
    ∀ n ≤ N, ∀ (p : Fin (s + 1)) (j : Fin 5),
      vf (((rowsRO δ c N m).getD n zeroA)[p.1]'p.2) j = FR δ c (N + 1 - m) n p j
  | 0, _ => by
    refine ⟨by simp [rowsRO], fun n hn p j => ?_⟩
    have hlt : n < (rowsRO δ c N 0).size := by simp [rowsRO]; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    simp only [rowsRO, Array.getElem_ofFn]
    rw [FR_top δ c (by omega)]
    split_ifs with h
    · exact vf_startA p j
    · simp [zeroA, Vector.getElem_replicate, vf_z]
  | m + 1, hm => by
    obtain ⟨hsz, ih⟩ := rowsRO_spec N m (by omega)
    have hk : N + 1 - m = N - m + 1 := by omega
    rw [hk] at ih
    rw [show N + 1 - (m + 1) = N - m by omega]
    simp only [rowsRO, rowRO]
    refine (fun H => ⟨H.1, fun n hn p j => H.2 n (by omega) p j⟩) (build_pred zeroA _ (fun n (v : Vector V5 (s + 1)) =>
        ∀ (p : Fin (s + 1)) (j : Fin 5), vf (v[p.1]'p.2) j = FR δ c (N - m) n p j) (N + 1)
      (fun A hA hi => ?_) (N + 1) le_rfl)
    intro p j
    split_ifs with h
    · rw [pushA_spec, ih A.size (by omega), FR_succ δ c h]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Vector.getElem_ofFn, Fin.eta, Fin.is_lt, true_and]
      split_ifs
      · exact hi _ (by omega) q _
      · rfl
    · rw [ih A.size (by omega), FR_eq_succ δ c h]

theorem osRO_spec (N : ℕ) : ∀ n ≤ N, ∀ (p : Fin (s + 1)) (j : Fin 5),
    vf ((osRO δ c (rowsRO δ c N (N + 1)) n)[p.1]'p.2) j = OR δ c n p j
  | 0, _, p, j => by
    rw [osRO, ((rowsRO_spec δ c N (N + 1) le_rfl).2 0 (Nat.zero_le _) p j), Nat.sub_self, OR_zero]
  | n + 1, hn, p, j => by
    rw [osRO, pushA_spec, ((rowsRO_spec δ c N (N + 1) le_rfl).2 (n + 1) hn p j), Nat.sub_self, OR_succ]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Vector.getElem_ofFn, Fin.eta, Fin.is_lt, true_and]
    split_ifs
    · exact osRO_spec N n (by omega) q _
    · rfl

theorem ordCountsR_vf (N : ℕ) (p : Fin (s + 1)) (j : Fin 5) :
    vf ((ordCountsR N δ c)[p.1]'p.2) j = OR δ c N p j :=
  osRO_spec δ c N N le_rfl p j

theorem eCountsR_vf (N : ℕ) (p : Fin (s + 1)) (j : Fin 5) :
    vf ((eCountsR N δ c)[p.1]'p.2) j = (cnt δ c N p j : Z) - OR δ c N p j := by
  simp only [eCountsR, Vector.getElem_ofFn]
  rw [vf_add, vf_neg, counts_vf, ordCountsR_vf, sub_eq_add_neg]

end Prog

section Sound
variable {s : ℕ} (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5)

theorem sum_cntR (N : ℕ) (f : Fin (s + 1) → Fin 5) (j : Fin 5) :
    ∑ q : Fin (s + 1), (cnt δ c N q (j - f q) : Z) =
      (((wordsOf N).countP fun w => decide (csum δ c 0 w.reverse + f (runW δ 0 w.reverse) = j) : ℕ) : Z) := by
  rw [countP_fiber (fun w => runW δ 0 w.reverse)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [cnt]
  congr 2
  funext w
  simp only [Bool.decide_and]
  by_cases hq : runW δ 0 w.reverse = q
  · simp only [hq, decide_true, Bool.true_and]
    congr 1
    exact propext ⟨fun h => by rw [h]; abel, fun h => eq_sub_of_add_eq h⟩
  · simp [hq]

/-- Shared part of the two proofs: the counts of `E_124` and of the ordered words by the value read from the right. -/
theorem setupR (f : Fin (s + 1) → Fin 5)
    (H : Equi (fun r : Fin 5 => ((Auto.E124.filter fun w => (AutoK.stat δ c f w.reverse).val = r).length : ℤ))) :
    let f' : Fin (s + 1) → Fin 5 := fun q => f q - f 0
    let v : List ℕ → Fin 5 := fun w => csum δ c 0 w + f' (runW δ 0 w)
    let e : Fin 5 → ℕ := fun j => (wordsOf 124).countP fun w => !ordered w && decide (v w.reverse = j)
    let o : Fin 5 → ℕ := fun j => (wordsOf 124).countP fun w => ordered w && decide (v w.reverse = j)
    f' 0 = 0 ∧ (∀ j, e j = e 0) ∧ (∀ j, ∑ q : Fin (s + 1), (cnt δ c 124 q (j - f' q) : Z) = ((e j + o j : ℕ) : Z)) ∧
      (∀ j, ∑ q : Fin (s + 1), OR δ c 124 q (j - f' q) = (o j : Z)) := by
  intro f' v e o
  have hstat : ∀ w, AutoK.stat δ c f w = v w + f 0 := by
    intro w
    show AutoK.statFrom δ c f 0 w = _
    rw [statFrom_eq]
    simp only [v, f']
    abel
  have hE : ∀ r : Fin 5, (Auto.E124.filter fun w => (AutoK.stat δ c f w.reverse).val = r).length = e (r - f 0) := by
    intro r
    rw [Auto.E124, ← List.countP_eq_length_filter, List.countP_filter]
    simp only [e]
    congr 1
    funext w
    rw [Bool.and_comm, hstat]
    congr 2
    apply propext
    constructor
    · intro h; have : v w.reverse + f 0 = r := Fin.ext h; rw [← this]; abel
    · intro h; rw [h, sub_add_cancel]; rfl
  refine ⟨by simp [f'], fun j => ?_, fun j => ?_, fun j => ?_⟩
  · have := H (j + f 0) (0 + f 0)
    dsimp only at this
    rw [hE, hE, add_sub_cancel_right, add_sub_cancel_right] at this
    exact_mod_cast this
  · rw [sum_cntR, countP_split _ (fun w => ordered w), add_comm]
  · simp only [OR]
    rw [Finset.sum_comm]
    simp only [o]
    rw [← sum_Oset 124 (fun w => v w.reverse = j)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single (runW δ 0 w.reverse)]
    · simp only [true_and, v]
      congr 1
      exact propext ⟨fun h => by rw [h]; abel, fun h => eq_sub_of_add_eq h⟩
    · intro q _ hq; simp [Ne.symm hq]
    · simp

/-- **The prefilter is sound for the statistic read from the right.** -/
theorem pref_soundR (hp : prefOK 124 δ c = true) (f : Fin (s + 1) → Fin 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter fun w => (AutoK.stat δ c f w.reverse).val = r).length : ℤ)) := by
  intro H
  obtain ⟨hf0, heq, hsum, -⟩ := setupR δ c f H
  dsimp only at hf0 heq hsum
  have ho_le : ∀ j : Fin 5, (wordsOf 124).countP (fun w => ordered w &&
      decide (csum δ c 0 w.reverse + (f (runW δ 0 w.reverse) - f 0) = j)) ≤ 2841940500 := by
    intro j
    rw [← countP_ordered_124]
    exact List.countP_mono_left fun w _ h => by simp only [Bool.and_eq_true] at h; exact h.1
  refine fl_spec small (fun D => |D| ≤ 2841940500) small_of (gtab (counts 124 δ c)) s 1 _ _ _ _ hp
    (fun k => if h : k < s + 1 then f ⟨k, h⟩ - f 0 else 0)
    (fun i => ((wordsOf 124).countP (fun w => ordered w &&
      decide (csum δ c 0 w.reverse + (f (runW δ 0 w.reverse) - f 0) = i.succ)) : ℤ) -
      (wordsOf 124).countP (fun w => ordered w &&
      decide (csum δ c 0 w.reverse + (f (runW δ 0 w.reverse) - f 0) = 0))) (fun i => ?_) ⟨?_, ?_, ?_, ?_⟩
  · have := ho_le i.succ; have := ho_le 0
    rw [abs_le]; constructor <;> omega
  all_goals
    first
    | (have h := loop_sum δ c 124 (fun q => f q - f 0) hf0 0; simp only [cx0] at h; rw [h])
    | (have h := loop_sum δ c 124 (fun q => f q - f 0) hf0 1; simp only [cx1] at h; rw [h])
    | (have h := loop_sum δ c 124 (fun q => f q - f 0) hf0 2; simp only [cx2] at h; rw [h])
    | (have h := loop_sum δ c 124 (fun q => f q - f 0) hf0 3; simp only [cx3] at h; rw [h])
    rw [Finset.sum_sub_distrib, hsum, hsum 0, heq (Fin.succ _)]
    push_cast
    ring

/-- **The exact check read from the right is sound.** -/
theorem exact_soundR (hp : exactOKR 124 δ c = true) (f : Fin (s + 1) → Fin 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter fun w => (AutoK.stat δ c f w.reverse).val = r).length : ℤ)) := by
  intro H
  obtain ⟨hf0, heq, hX, hO⟩ := setupR δ c f H
  dsimp only at hf0 heq hX hO
  have hsum : ∀ j, ∑ q : Fin (s + 1), vf ((eCountsR 124 δ c)[q.1]'q.2) (j - (f q - f 0)) =
      ((wordsOf 124).countP fun w => !ordered w &&
        decide (csum δ c 0 w.reverse + (f (runW δ 0 w.reverse) - f 0) = j) : ℕ) := by
    intro j
    simp only [eCountsR_vf]
    rw [Finset.sum_sub_distrib, hX, hO]
    push_cast; ring
  have hok : ∀ (x : UInt64) (D : ℤ), D = 0 → φ x = D → (x == 0) = true := by
    rintro x D rfl h
    have h' : ((x.toNat : ℕ) : Z) = ((0 : ℕ) : Z) := by rw [← φ, h]; simp
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    have hx := UInt64.toNat_lt x
    rw [Nat.mod_eq_of_lt hx] at h'
    simp only [beq_iff_eq]
    exact UInt64.toNat_inj.mp (by simpa using h')
  refine fl_spec (fun x => x == 0) (fun D => D = 0) hok (gtab (eCountsR 124 δ c)) s 1 _ _ _ _ hp
    (fun k => if h : k < s + 1 then f ⟨k, h⟩ - f 0 else 0) (fun _ => 0) (fun _ => rfl) ⟨?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (have h := loop_sumU (eCountsR 124 δ c) (fun q => f q - f 0) hf0 0; simp only [cx0] at h; rw [h])
    | (have h := loop_sumU (eCountsR 124 δ c) (fun q => f q - f 0) hf0 1; simp only [cx1] at h; rw [h])
    | (have h := loop_sumU (eCountsR 124 δ c) (fun q => f q - f 0) hf0 2; simp only [cx2] at h; rw [h])
    | (have h := loop_sumU (eCountsR 124 δ c) (fun q => f q - f 0) hf0 3; simp only [cx3] at h; rw [h])
    rw [Finset.sum_sub_distrib, hsum, hsum 0, heq (Fin.succ _)]
    ring

/-- **`checkBoth` is sound**: if it passes, no final weight makes the statistic of `(δ, c, f)` equidistributed mod 5
on `E_124`, read from the left or from the right. -/
theorem checkBoth_sound (hp : checkBoth 124 δ c = true) (f : Fin (s + 1) → Fin 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter fun w => (AutoK.stat δ c f w).val = r).length : ℤ)) ∧
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter fun w => (AutoK.stat δ c f w.reverse).val = r).length : ℤ)) := by
  rcases Bool.or_eq_true_iff.mp hp with h | h
  · exact ⟨pref_sound δ c h f, pref_soundR δ c h f⟩
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨exact_sound δ c h1 f, exact_soundR δ c h2 f⟩

end Sound

end Crank.K125.A6OrdR
