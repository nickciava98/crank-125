import Crank.K125.AutoRDefs
import CrankSix.A6
/-! # K125, automata with `s + 1` states: the counts of all words (correctness of `CrankFast.counts`)

`CrankFast.counts N δ c` is a forward dynamic programme over `UInt64`. Read in `ZMod (2^64)` through `φ`, its entry
`p`, component `j` is the number of words of weight `N` whose run from 0 ends in `p` and whose weight sum is `j`
(`counts_spec`). -/
namespace Crank.K125.A6Count
open Crank Crank.K125 CrankFast

abbrev Z := ZMod (2 ^ 64)

/-- `UInt64` read in `ZMod (2^64)`. -/
def φ (x : UInt64) : Z := (x.toNat : Z)

theorem φ_add (a b : UInt64) : φ (a + b) = φ a + φ b := by
  simp only [φ, UInt64.toNat_add, ZMod.natCast_mod, Nat.cast_add]

theorem φ_sub (a b : UInt64) : φ (a - b) = φ a - φ b := by
  simp only [φ, UInt64.toNat_sub, ZMod.natCast_mod]
  have hb : b.toNat ≤ 2 ^ 64 := (UInt64.toNat_lt b).le
  rw [Nat.cast_add, Nat.cast_sub hb, ZMod.natCast_self]
  ring

theorem φ_zero : φ 0 = 0 := by simp [φ]

theorem φ_one : φ 1 = 1 := by simp [φ]

/-- A `V5` as a function of the residue. -/
def vf (u : V5) (j : Fin 5) : Z := φ (u.get j)

theorem vf_add (u v : V5) (j : Fin 5) : vf (u.add v) j = vf u j + vf v j := by
  fin_cases j <;> exact φ_add _ _

theorem vf_rot (u : V5) (r j : Fin 5) : vf (u.rot r) j = vf u (j - r) := by
  fin_cases r <;> fin_cases j <;> rfl

theorem vf_z (j : Fin 5) : vf V5.z j = 0 := by fin_cases j <;> exact φ_zero

section
variable {s : ℕ}

theorem ite_lt_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (A : Prop) [Decidable A] (q : ℕ) (x : M) :
    (if q < k + 1 ∧ A then x else 0) = (if q < k ∧ A then x else 0) + (if q = k ∧ A then x else 0) := by
  by_cases hA : A
  · by_cases h1 : q < k
    · simp [hA, h1, show q < k + 1 by omega, show q ≠ k by omega]
    · by_cases h2 : q = k
      · simp [hA, h2]
      · simp [hA, h1, h2, show ¬ q < k + 1 by omega]
  · simp [hA]

/-- **`pushA`**: entry `p` gains `rot src[q] cl[q]` for every `q < k` with `dl[q] = p`. -/
theorem pushA_spec (dl : Vector (Fin (s + 1)) (s + 1)) (cl : Vector (Fin 5) (s + 1)) (src : Vector V5 (s + 1)) :
    ∀ (k : ℕ) (acc : Vector V5 (s + 1)) (p : Fin (s + 1)) (j : Fin 5),
      vf ((pushA dl cl src k acc)[p.1]'p.2) j = vf (acc[p.1]'p.2) j +
        ∑ q : Fin (s + 1), if q.1 < k ∧ dl[q.1]'q.2 = p then vf (src[q.1]'q.2) (j - cl[q.1]'q.2) else 0
  | 0, acc, p, j => by simp [pushA]
  | k + 1, acc, p, j => by
    rw [pushA]
    split_ifs with hk
    · rw [pushA_spec dl cl src k _ p j, Vector.getElem_set]
      simp_rw [ite_lt_succ k _ _ _]
      rw [Finset.sum_add_distrib]
      have hsingle : (∑ q : Fin (s + 1), if q.1 = k ∧ dl[q.1]'q.2 = p then vf (src[q.1]'q.2) (j - cl[q.1]'q.2)
          else 0) = if dl[k]'hk = p then vf (src[k]'hk) (j - cl[k]'hk) else 0 := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro q _ hq
          have : q.1 ≠ k := fun h => hq (Fin.ext h)
          simp [this]
        · simp
      rw [hsingle]
      by_cases hd : (dl[k]'hk).1 = p.1
      · have hd' : dl[k]'hk = p := Fin.ext hd
        simp only [hd', ite_true, vf_add, vf_rot]
        ring
      · have hd' : dl[k]'hk ≠ p := fun h => hd (congrArg Fin.val h)
        simp [hd, hd']
    · rw [pushA_spec dl cl src k acc p j]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      have h1 : q.1 < k := by have := q.2; omega
      have h2 : q.1 < k + 1 := by omega
      simp [h1, h2]

theorem pushA_zero (dl : Vector (Fin (s + 1)) (s + 1)) (cl : Vector (Fin 5) (s + 1)) (src : Vector V5 (s + 1))
    (p : Fin (s + 1)) (j : Fin 5) :
    vf ((pushA dl cl src (s + 1) zeroA)[p.1]'p.2) j =
      ∑ q : Fin (s + 1), if dl[q.1]'q.2 = p then vf (src[q.1]'q.2) (j - cl[q.1]'q.2) else 0 := by
  rw [pushA_spec, zeroA, Vector.getElem_replicate, vf_z, zero_add]
  exact Finset.sum_congr rfl fun q _ => by simp [q.2]

end

/-! ## Words -/

section Words
variable {s : ℕ} (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5)

theorem runW_append : ∀ (q : Fin (s + 1)) (u v : List ℕ), runW δ q (u ++ v) = runW δ (runW δ q u) v
  | _, [], _ => rfl
  | q, x :: u, v => runW_append (δ q (li x)) u v

theorem csum_append : ∀ (q : Fin (s + 1)) (u v : List ℕ),
    csum δ c q (u ++ v) = csum δ c q u + csum δ c (runW δ q u) v
  | _, [], _ => by simp [csum, runW]
  | q, x :: u, v => by
    simp only [List.cons_append, csum, runW]
    rw [csum_append (δ q (li x)) u v, add_assoc]

/-- Words of weight `n` whose reversal runs from 0 to `p` with weight sum `j`. -/
def cnt (n : ℕ) (p : Fin (s + 1)) (j : Fin 5) : ℕ :=
  (wordsOf n).countP fun w => decide (runW δ 0 w.reverse = p ∧ csum δ c 0 w.reverse = j)

theorem countP_fiber {α : Type*} (g : α → Fin (s + 1)) (P : α → Bool) : ∀ L : List α,
    (L.countP P : Z) = ∑ q : Fin (s + 1), ((L.countP fun x => decide (g x = q) && P x : ℕ) : Z)
  | [] => by simp
  | a :: L => by
    simp only [List.countP_cons, Nat.cast_add, Finset.sum_add_distrib, countP_fiber g P L]
    congr 1
    by_cases ha : P a = true
    · rw [Finset.sum_eq_single (g a)]
      · simp [ha]
      · intro q _ hq; simp [Ne.symm hq]
      · simp
    · simp [ha]

theorem cnt_step (n : ℕ) (l : Fin 2) (x : ℕ) (hx : li x = l) (p : Fin (s + 1)) (j : Fin 5) :
    (((wordsOf n).map (x :: ·)).countP
        (fun w => decide (runW δ 0 w.reverse = p ∧ csum δ c 0 w.reverse = j)) : Z) =
      ∑ q : Fin (s + 1), if δ q l = p then (cnt δ c n q (j - c q l) : Z) else 0 := by
  rw [List.countP_map, countP_fiber (fun w => runW δ 0 w.reverse)]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : δ q l = p
  · simp only [hq, ↓reduceIte]
    rw [cnt]
    congr 1
    refine List.countP_congr fun w _ => ?_
    simp only [Function.comp, List.reverse_cons, runW_append, csum_append, runW, csum, hx, add_zero,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, -, h2⟩; exact ⟨rfl, eq_sub_of_add_eq h2⟩
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, hq, by rw [h2]; abel⟩
  · simp only [hq, ↓reduceIte]
    rw [List.countP_eq_zero.mpr, Nat.cast_zero]
    refine fun w _ => ?_
    simp only [Function.comp, List.reverse_cons, runW_append, csum_append, runW, csum, hx,
      Bool.and_eq_true, decide_eq_true_eq, not_and]
    rintro rfl h; exact absurd h hq

theorem cnt_succ_succ (n : ℕ) (p : Fin (s + 1)) (j : Fin 5) :
    (cnt δ c (n + 2) p j : Z) =
      (∑ q : Fin (s + 1), if δ q 0 = p then (cnt δ c (n + 1) q (j - c q 0) : Z) else 0) +
      ∑ q : Fin (s + 1), if δ q 1 = p then (cnt δ c n q (j - c q 1) : Z) else 0 := by
  rw [cnt, wordsOf, List.countP_append, Nat.cast_add, cnt_step δ c (n + 1) 0 1 rfl, cnt_step δ c n 1 2 rfl]

end Words

/-! ## The forward programme -/

section Fwd
variable {s : ℕ} (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5)

theorem vf_startA (p : Fin (s + 1)) (j : Fin 5) :
    vf ((startA (s := s))[p.1]'p.2) j = if p = 0 ∧ j = 0 then 1 else 0 := by
  rw [startA, Vector.getElem_set]
  by_cases hp : p = 0
  · subst hp
    fin_cases j <;> first | exact φ_one | exact φ_zero
  · have h0 : (0 : ℕ) ≠ p.1 := fun h => hp (Fin.ext h.symm)
    simp [h0, hp, zeroA, Vector.getElem_replicate, vf_z]

theorem cnt_zero (p : Fin (s + 1)) (j : Fin 5) :
    (cnt δ c 0 p j : Z) = if p = 0 ∧ j = 0 then 1 else 0 := by
  by_cases h : p = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [cnt, wordsOf, runW, csum]
  · simp only [eq_false h, ↓reduceIte]
    simp only [cnt, wordsOf, List.reverse_nil, List.countP_singleton, runW, csum]
    have : ¬ ((0 : Fin (s + 1)) = p ∧ (0 : Fin 5) = j) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
    simp [this]

theorem cnt_one (p : Fin (s + 1)) (j : Fin 5) :
    (cnt δ c 1 p j : Z) = if δ 0 0 = p ∧ c 0 0 = j then 1 else 0 := by
  have e : runW δ 0 [1] = δ 0 0 ∧ csum δ c 0 [1] = c 0 0 := ⟨rfl, by simp [csum, li]⟩
  by_cases h : δ 0 0 = p ∧ c 0 0 = j
  · simp [cnt, wordsOf, e.1, e.2, h]
  · simp [cnt, wordsOf, e.1, e.2, h]

/-- The forward programme of `counts`, with the tables of `δ` and `c` as vectors. -/
abbrev fwdV (n : ℕ) : Vector V5 (s + 1) × Vector V5 (s + 1) :=
  fwd (Vector.ofFn fun q => δ q 0) (Vector.ofFn fun q => δ q 1) (Vector.ofFn fun q => c q 0)
    (Vector.ofFn fun q => c q 1) n

theorem fwd_spec : ∀ n : ℕ,
    (∀ (p : Fin (s + 1)) (j : Fin 5), vf ((fwdV δ c n).1[p.1]'p.2) j = cnt δ c n p j) ∧
    (∀ (p : Fin (s + 1)) (j : Fin 5), vf ((fwdV δ c n).2[p.1]'p.2) j = cnt δ c (n + 1) p j)
  | 0 => by
    refine ⟨fun p j => ?_, fun p j => ?_⟩
    · simp only [fwdV, fwd]
      rw [vf_startA, cnt_zero]
    · simp only [fwdV, fwd]
      rw [pushA_zero, cnt_one]
      simp only [Vector.getElem_ofFn, Fin.eta]
      rw [Finset.sum_eq_single 0]
      · rw [vf_startA]
        by_cases h1 : δ 0 0 = p
        · simp [h1, sub_eq_zero, eq_comm]
        · simp [h1]
      · intro q _ hq
        split_ifs <;> simp_all [vf_startA]
      · simp
  | n + 1 => by
    obtain ⟨-, ih2⟩ := fwd_spec n
    have ih1 := (fwd_spec n).1
    refine ⟨fun p j => ?_, fun p j => ?_⟩
    · simp only [fwdV, fwd]
      exact ih2 p j
    · simp only [fwdV, fwd]
      rw [pushA_spec, pushA_zero, cnt_succ_succ]
      simp only [Vector.getElem_ofFn, Fin.eta, Fin.is_lt, true_and]
      congr 1
      · refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> simp [ih2]
      · refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> simp [ih1]

end Fwd

/-! ## The loop over the final weights -/

section Loop

/-- `|D| ≤ |O_124|` and `φ x = D` give `small x`. -/
theorem small_of (x : UInt64) (D : ℤ) (hD : |D| ≤ 2841940500) (h : φ x = D) : small x = true := by
  have hx := UInt64.toNat_lt x
  have h' : ((x.toNat : ℤ) : Z) = (D : Z) := by rw [← h, φ]; push_cast; rfl
  rw [ZMod.intCast_eq_intCast_iff'] at h'
  have hB : Bnd.toNat = 2841940500 := by decide
  have hB' : (0 - Bnd).toNat = 2 ^ 64 - 2841940500 := by decide
  simp only [small, Bool.or_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, hB, hB']
  rcases abs_le.mp hD with ⟨h1, h2⟩
  push_cast at h'
  norm_num at h' hx ⊢
  omega

/-- Component `i` (`1..4`) of a `V5`. -/
def cx (u : V5) : Fin 4 → UInt64
  | ⟨0, _⟩ => u.x1
  | ⟨1, _⟩ => u.x2
  | ⟨2, _⟩ => u.x3
  | _ => u.x4

@[simp] theorem cx0 (u : V5) : cx u 0 = u.x1 := rfl
@[simp] theorem cx1 (u : V5) : cx u 1 = u.x2 := rfl
@[simp] theorem cx2 (u : V5) : cx u 2 = u.x3 := rfl
@[simp] theorem cx3 (u : V5) : cx u 3 = u.x4 := rfl

/-- The sum of the component `i` of the entries chosen by `g` for the states `k, …, k + m - 1`. -/
def chosen (G : Array V5) (g : ℕ → Fin 5) (m k : ℕ) (i : Fin 4) : Z :=
  ∑ t ∈ Finset.range m, φ (cx (G.getD (5 * (k + t) + (g (k + t)).val) V5.z) i)

/-- **The loop**: if `fl` passes, no choice of the final weights makes the four differences small. -/
theorem fl_spec (ok : UInt64 → Bool) (Good : ℤ → Prop) (hok : ∀ x D, Good D → φ x = D → ok x = true)
    (G : Array V5) : ∀ (m k : ℕ) (d1 d2 d3 d4 : UInt64), fl ok G m k d1 d2 d3 d4 = true →
    ∀ (g : ℕ → Fin 5) (D : Fin 4 → ℤ), (∀ i, Good (D i)) →
      ¬ (φ d1 + chosen G g m k 0 = D 0 ∧ φ d2 + chosen G g m k 1 = D 1 ∧ φ d3 + chosen G g m k 2 = D 2 ∧
        φ d4 + chosen G g m k 3 = D 3)
  | 0, k, d1, d2, d3, d4, h, g, D, hD => by
    rintro ⟨e1, e2, e3, e4⟩
    simp only [chosen, Finset.range_zero, Finset.sum_empty, add_zero] at e1 e2 e3 e4
    simp only [fl, Bool.not_eq_true', Bool.and_eq_false_iff] at h
    rw [hok d1 _ (hD 0) e1, hok d2 _ (hD 1) e2, hok d3 _ (hD 2) e3, hok d4 _ (hD 3) e4] at h
    simp at h
  | m + 1, k, d1, d2, d3, d4, h, g, D, hD => by
    rintro ⟨e1, e2, e3, e4⟩
    have hsplit : ∀ i, chosen G g (m + 1) k i =
        φ (cx (G.getD (5 * k + (g k).val) V5.z) i) + chosen G g m (k + 1) i := by
      intro i
      rw [chosen, Finset.sum_range_succ', chosen, add_comm]
      simp only [add_zero]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show k + (t + 1) = k + 1 + t by omega]
    simp only [fl, Bool.and_eq_true] at h
    have key : ∀ v : Fin 5, g k = v →
        fl ok G m (k + 1) (d1 + (G.getD (5 * k + v.val) V5.z).x1) (d2 + (G.getD (5 * k + v.val) V5.z).x2)
          (d3 + (G.getD (5 * k + v.val) V5.z).x3) (d4 + (G.getD (5 * k + v.val) V5.z).x4) = true → False := by
      intro v hv hfl
      refine fl_spec ok Good hok G m (k + 1) _ _ _ _ hfl g D hD ⟨?_, ?_, ?_, ?_⟩
      · rw [φ_add, ← e1, hsplit, hv]; simp only [cx0]; ring
      · rw [φ_add, ← e2, hsplit, hv]; simp only [cx1]; ring
      · rw [φ_add, ← e3, hsplit, hv]; simp only [cx2]; ring
      · rw [φ_add, ← e4, hsplit, hv]; simp only [cx3]; ring
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
    have hg : g k = 0 ∨ g k = 1 ∨ g k = 2 ∨ g k = 3 ∨ g k = 4 := by
      generalize g k = v; fin_cases v <;> simp
    rcases hg with hg | hg | hg | hg | hg
    · exact key 0 hg (by simpa using h0)
    · exact key 1 hg (by simpa using h1)
    · exact key 2 hg (by simpa using h2)
    · exact key 3 hg (by simpa using h3)
    · exact key 4 hg (by simpa using h4)

end Loop

/-! ## The table of differences and the counts of all words -/

section Table
variable {s : ℕ}

theorem gtab_get (U : Vector V5 (s + 1)) (q : Fin (s + 1)) (r : Fin 5) :
    (gtab U).getD (5 * q.1 + r.1) V5.z = V5.dif (U[q.1]'q.2) r := by
  have hlt : 5 * q.1 + r.1 < (gtab U).size := by
    simp only [gtab, Array.size_ofFn]; have := q.2; have := r.2; nlinarith
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [gtab, Array.getElem_ofFn]
  have h1 : (5 * q.1 + r.1) / 5 = q.1 := by have := r.2; omega
  have h2 : (5 * q.1 + r.1) % 5 = r.1 := by have := r.2; omega
  congr 1
  · simp only [h1]
  · exact Fin.ext h2

theorem φ_dif (u : V5) (r : Fin 5) (i : Fin 4) :
    φ (cx (V5.dif u r) i) = vf u (i.succ - r) - vf u (0 - r) := by
  rw [← vf_rot, ← vf_rot]
  fin_cases i <;> exact φ_sub _ _

end Table

section Stat
variable {s : ℕ} (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5)

theorem statFrom_eq (f : Fin (s + 1) → Fin 5) : ∀ (q : Fin (s + 1)) (w : List ℕ),
    AutoK.statFrom δ c f q w = csum δ c q w + f (runW δ q w)
  | q, [] => by simp only [AutoK.statFrom, csum, runW]; exact (zero_add _).symm
  | q, x :: w => by
    simp only [AutoK.statFrom, csum, runW]
    rw [statFrom_eq f _ w]
    exact (add_assoc _ _ _).symm

/-- The counts of all words of weight `N` by the value of `csum + f ∘ run`. -/
theorem sum_cnt (N : ℕ) (f : Fin (s + 1) → Fin 5) (j : Fin 5) :
    ∑ q : Fin (s + 1), (cnt δ c N q (j - f q) : Z) =
      (((wordsOf N).countP fun w => decide (csum δ c 0 w + f (runW δ 0 w) = j) : ℕ) : Z) := by
  have hrev : ((wordsOf N).countP fun w => decide (csum δ c 0 w + f (runW δ 0 w) = j)) =
      (wordsOf N).countP fun w => decide (csum δ c 0 w.reverse + f (runW δ 0 w.reverse) = j) := by
    rw [← (AutoK.perm_reverse_wordsOf N).countP_eq, List.countP_map]
    rfl
  rw [hrev, countP_fiber (fun w => runW δ 0 w.reverse)]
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

end Stat

/-! ## Ordered words of weight 124 -/

section Ordered

theorem wt_one : ∀ (w : List ℕ), AutoK.wt (s := 0) (fun _ _ => 0) (fun _ _ => (1 : ℤ)) (fun _ => 1) 0 w = 1
  | [] => rfl
  | x :: w => by
    rw [AutoK.wt, one_mul]
    exact wt_one w

theorem osIter_124 : CrankFast.pick (CrankFast.osIter (s := 0) (fun _ _ => 0) (fun _ _ => (1 : ℤ))
    (CrankFast.rows (fun _ _ => 0) (fun _ _ => 1) (fun _ => 1) 124 125) 124) 0 = 2841940500 := by
  native_decide

/-- **`|O_124| = p(124)`.** -/
theorem countP_ordered_124 : (wordsOf 124).countP (fun w => ordered w) = 2841940500 := by
  have h := osIter_124
  rw [AutoK.osIter_spec (fun _ _ => 0) (fun _ _ => (1 : ℤ)) (fun _ => 1) 124 124 le_rfl, AutoK.pick_mkV,
    AutoK.OS] at h
  simp only [wt_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hc : (Auto.Oset 124).card = (wordsOf 124).countP (fun w => ordered w) := by
    rw [Auto.Oset, Auto.Wf, List.countP_eq_length_filter, ← List.toFinset_filter,
      List.toFinset_card_of_nodup ((Auto.nodup_wordsOf 124).filter _)]
  rw [← hc]
  exact_mod_cast h

end Ordered

/-! ## The prefilter is sound -/

section Main
variable {s : ℕ} (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5)

theorem counts_vf (N : ℕ) (p : Fin (s + 1)) (j : Fin 5) :
    vf ((counts N δ c)[p.1]'p.2) j = cnt δ c N p j := (fwd_spec δ c N).1 p j

theorem countP_split {α : Type*} (P Q : α → Bool) (L : List α) :
    L.countP P = L.countP (fun x => Q x && P x) + L.countP (fun x => !Q x && P x) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.countP_cons, ih]
    cases Q a <;> cases P a <;> simp <;> omega

/-- The differences seen by the loop, as sums over the states. -/
theorem loop_sum (N : ℕ) (f' : Fin (s + 1) → Fin 5) (hf : f' 0 = 0) (i : Fin 4) :
    φ (cx ((gtab (counts N δ c)).getD 0 V5.z) i) +
        chosen (gtab (counts N δ c)) (fun k => if h : k < s + 1 then f' ⟨k, h⟩ else 0) s 1 i =
      ∑ q : Fin (s + 1), ((cnt δ c N q (i.succ - f' q) : Z) - cnt δ c N q (0 - f' q)) := by
  rw [Fin.sum_univ_succ]
  congr 1
  · have h0 := gtab_get (counts N δ c) 0 0
    simp only [Fin.val_zero, mul_zero, add_zero] at h0
    rw [h0, φ_dif, hf]
    exact congrArg₂ (· - ·) (counts_vf δ c N 0 _) (counts_vf δ c N 0 _)
  · rw [chosen, Finset.sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    have ht : 1 + t.1 < s + 1 := by omega
    simp only [ht, ↓reduceDIte]
    have hq := gtab_get (counts N δ c) ⟨1 + t.1, ht⟩ (f' ⟨1 + t.1, ht⟩)
    rw [hq, φ_dif, counts_vf, counts_vf]
    have hs : (⟨1 + t.1, ht⟩ : Fin (s + 1)) = t.succ := Fin.ext (by simp [Fin.val_succ]; omega)
    rw [hs]

/-- **The prefilter is sound**: if `prefOK 124 δ c` passes, then for every final weight `f` the statistic of the
automaton `(δ, c, f)` read from the left is not equidistributed mod 5 on `E_124`. -/
theorem pref_sound (hp : prefOK 124 δ c = true) (f : Fin (s + 1) → Fin 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter fun w => (AutoK.stat δ c f w).val = r).length : ℤ)) := by
  intro H
  set f' : Fin (s + 1) → Fin 5 := fun q => f q - f 0 with hf'
  have hf0 : f' 0 = 0 := by simp [hf']
  set v : List ℕ → Fin 5 := fun w => csum δ c 0 w + f' (runW δ 0 w) with hv
  have hstat : ∀ w, AutoK.stat δ c f w = v w + f 0 := by
    intro w
    show AutoK.statFrom δ c f 0 w = _
    rw [statFrom_eq]
    simp only [hv, hf']
    abel
  set e : Fin 5 → ℕ := fun j => (wordsOf 124).countP fun w => !ordered w && decide (v w = j) with he
  set o : Fin 5 → ℕ := fun j => (wordsOf 124).countP fun w => ordered w && decide (v w = j) with ho
  have hE : ∀ r : Fin 5, (Auto.E124.filter fun w => (AutoK.stat δ c f w).val = r).length = e (r - f 0) := by
    intro r
    rw [Auto.E124, ← List.countP_eq_length_filter, List.countP_filter, he]
    congr 1
    funext w
    rw [Bool.and_comm, hstat]
    congr 2
    apply propext
    constructor
    · intro h; have : v w + f 0 = r := Fin.ext h; rw [← this]; abel
    · intro h; rw [h, sub_add_cancel]; rfl
  have heq : ∀ j, e j = e 0 := by
    intro j
    have := H (j + f 0) (0 + f 0)
    dsimp only at this
    rw [hE, hE, add_sub_cancel_right, add_sub_cancel_right] at this
    exact_mod_cast this
  have hX : ∀ j, (wordsOf 124).countP (fun w => decide (v w = j)) = e j + o j := by
    intro j
    rw [countP_split _ (fun w => ordered w), add_comm]
  have ho_le : ∀ j, o j ≤ 2841940500 := by
    intro j
    rw [← countP_ordered_124]
    exact List.countP_mono_left fun w _ h => by simp only [Bool.and_eq_true] at h; exact h.1
  have hsum : ∀ j, ∑ q : Fin (s + 1), (cnt δ c 124 q (j - f' q) : Z) = ((e j + o j : ℕ) : Z) := by
    intro j
    rw [sum_cnt, hX]
  refine fl_spec small (fun D => |D| ≤ 2841940500) small_of (gtab (counts 124 δ c)) s 1 _ _ _ _ hp (fun k => if h : k < s + 1 then f' ⟨k, h⟩ else 0)
    (fun i => (o i.succ : ℤ) - o 0) (fun i => ?_) ⟨?_, ?_, ?_, ?_⟩
  · have := ho_le i.succ; have := ho_le 0
    rw [abs_le]; constructor <;> omega
  all_goals
    first
    | (have h := loop_sum δ c 124 f' hf0 0; simp only [cx0] at h; rw [h])
    | (have h := loop_sum δ c 124 f' hf0 1; simp only [cx1] at h; rw [h])
    | (have h := loop_sum δ c 124 f' hf0 2; simp only [cx2] at h; rw [h])
    | (have h := loop_sum δ c 124 f' hf0 3; simp only [cx3] at h; rw [h])
    rw [Finset.sum_sub_distrib, hsum, hsum 0, heq (Fin.succ _)]
    push_cast
    ring

end Main

end Crank.K125.A6Count
