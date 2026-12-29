import Crank.K125.AutoKDefs
import CrankFast.AutoR
/-! # K125, automata read from the right: correctness of the transposed programme

`CrankFast.totalR δ y fv N = ∑_{w ∈ E_N} wt 0 (rev w)` over any commutative ring (`totalR_eq`). -/
namespace Crank.K125.AutoK
open Crank Crank.K125

section RingR
variable {R : Type} [CommRing R] {s : ℕ}
variable (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (y : Fin (s + 1) → Fin 2 → R)

/-- Appending a word changes the final weights. -/
theorem wt_append_fv (fv : Fin (s + 1) → R) : ∀ (q : Fin (s + 1)) (u v : List ℕ),
    wt δ y fv q (u ++ v) = wt δ y (fun p => wt δ y fv p v) q u
  | q, [], v => rfl
  | q, x :: u, v => by rw [List.cons_append, wt, wt, wt_append_fv fv _ u v]

theorem wt_bv_append (p : Fin (s + 1)) (u v : List ℕ) :
    wt δ y (bv p) 0 (u ++ v) = ∑ p', wt δ y (bv p) p' v * wt δ y (bv p') 0 u := by
  rw [wt_append_fv, wt_lin]

theorem wt_bv_block (p p' : Fin (s + 1)) (v : List ℕ) :
    wt δ y (bv p) p' v = if CrankFast.runW δ p' v = p then CrankFast.prodW δ y p' v else 0 := by
  have := wt_append δ y (bv p) p' v []
  rw [List.append_nil] at this
  rw [this]
  simp only [wt, bv]
  split_ifs <;> simp

theorem wt_bv_split (p : Fin (s + 1)) (u v : List ℕ) :
    wt δ y (bv p) 0 (u ++ v) = ∑ p', if CrankFast.runW δ p' v = p then
      CrankFast.prodW δ y p' v * wt δ y (bv p') 0 u else 0 := by
  rw [wt_bv_append]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [wt_bv_block]
  split_ifs <;> simp

theorem pick_scat (c : Vector R (s + 1)) (e : Vector (Fin (s + 1)) (s + 1)) (b : Vector R (s + 1))
    (p : Fin (s + 1)) : CrankFast.pick (CrankFast.scat c e b) p =
      ∑ p' : Fin (s + 1), if e[(p' : ℕ)]'p'.isLt = p then CrankFast.pick c p' * CrankFast.pick b p' else 0 := by
  rw [CrankFast.scat, pick_mkV, List.sum_ofFn]

theorem reverse_pre (m : ℕ) : (Auto.pre m).reverse = CrankFast.rpre m := by
  simp [Auto.pre, CrankFast.rpre, List.reverse_replicate]

/-- `β(m, n)_p = ∑_{w ∈ B(m, n)} wt_{e_p} 0 (rev w)`. -/
def BR (m n : ℕ) (p : Fin (s + 1)) : R := ∑ w ∈ Auto.Bset m n, wt δ y (bv p) 0 w.reverse

/-- `o_n p = ∑_{w ∈ O_n} wt_{e_p} 0 (rev w)`. -/
def OR (n : ℕ) (p : Fin (s + 1)) : R := ∑ w ∈ Auto.Oset n, wt δ y (bv p) 0 w.reverse

theorem BR_succ (m n : ℕ) (p : Fin (s + 1)) : BR δ y m n p = BR δ y (m + 1) n p +
    (if m + 2 ≤ n then ∑ p', if CrankFast.runW δ p' (CrankFast.rpre m) = p then
      CrankFast.prodW δ y p' (CrankFast.rpre m) * BR δ y m (n - (m + 2)) p' else 0 else 0) := by
  split_ifs with h
  · simp only [BR]
    rw [Auto.Bset_split h, Finset.sum_union (Auto.Bset_disj m n), Finset.sum_map]
    congr 1
    simp only [Auto.preEmb_apply, List.reverse_append, reverse_pre]
    simp only [wt_bv_split]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
    · simp
  · rw [BR, Auto.Bset_eq_succ h, BR, add_zero]

theorem BR_top {m n : ℕ} (h : n < m + 2) (p : Fin (s + 1)) :
    BR δ y m n p = if n = 0 then (if p = 0 then 1 else 0) else 0 := by
  rw [BR, Auto.Bset_top h]
  split_ifs <;> simp_all [wt, bv, eq_comm]

theorem OR_zero (p : Fin (s + 1)) : OR δ y 0 p = BR δ y 0 0 p := by rw [OR, BR, Auto.Oset_zero]

theorem OR_succ (n : ℕ) (p : Fin (s + 1)) : OR δ y (n + 1) p = BR δ y 0 (n + 1) p +
    ∑ p', if δ p' 0 = p then y p' 0 * OR δ y n p' else 0 := by
  rw [OR, Auto.Oset_succ, Finset.sum_union (Auto.Oset_disj n), Finset.sum_map, BR]
  congr 1
  simp only [Auto.oneEmb_apply, List.reverse_cons]
  simp only [wt_bv_split]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ => ?_
  simp only [CrankFast.runW, CrankFast.prodW, li_one, mul_one]
  split_ifs
  · rw [OR, Finset.mul_sum]
  · simp

theorem rowTopR_spec (N n : ℕ) (hn : n ≤ N) :
    (CrankFast.rowTopR (R := R) (s := s) N).getD n CrankFast.zeroV = CrankFast.mkV fun p => BR δ y (N + 1) n p := by
  rw [CrankFast.rowTopR, build_eq, (Auto.build_spec CrankFast.zeroV _
    (fun i => if i = 0 then CrankFast.mkV (fun p : Fin (s + 1) => if p = 0 then (1 : R) else 0) else CrankFast.zeroV)
    (N + 1) (fun A _ _ => rfl) (N + 1) le_rfl).2 n (by omega)]
  simp only [BR_top δ y (show n < N + 1 + 2 by omega)]
  split_ifs <;> rfl

theorem rowsR_spec (N : ℕ) : ∀ k ≤ N + 1, ∀ n ≤ N,
    (CrankFast.rowsR δ y N k).getD n CrankFast.zeroV = CrankFast.mkV fun p => BR δ y (N + 1 - k) n p
  | 0, _, n, hn => rowTopR_spec δ y N n hn
  | k + 1, hk, n, hn => by
    have hm : N + 1 - (k + 1) = N - k := by omega
    have hm1 : N + 1 - k = N - k + 1 := by omega
    have ih := rowsR_spec N k (by omega)
    rw [hm1] at ih
    rw [hm, CrankFast.rowsR, CrankFast.rowStepR, build_eq]
    refine (Auto.build_spec CrankFast.zeroV _ (fun i => CrankFast.mkV fun p => BR δ y (N - k) i p) (N + 1)
      (fun A hA hi => ?_) (N + 1) le_rfl).2 n (by omega)
    simp only [CrankFast.rowFR]
    rw [ih A.size (by omega)]
    split_ifs with h
    · rw [hi _ (by omega)]
      refine mkV_congr fun p => ?_
      rw [pick_mkV, pick_scat, BR_succ δ y (N - k)]
      simp only [h, ↓reduceIte, pick_mkV, Vector.getElem_ofFn]
    · refine mkV_congr fun p => ?_
      rw [BR_succ δ y (N - k)]
      simp [h]

theorem osIterR_spec (N : ℕ) : ∀ n ≤ N,
    CrankFast.osIterR δ y (CrankFast.rowsR δ y N (N + 1)) n = CrankFast.mkV fun p => OR δ y n p
  | 0, _ => by
    rw [CrankFast.osIterR, rowsR_spec δ y N (N + 1) le_rfl 0 (Nat.zero_le _), Nat.sub_self]
    exact mkV_congr fun p => (OR_zero δ y p).symm
  | n + 1, hn => by
    rw [CrankFast.osIterR, osIterR_spec N n (by omega), rowsR_spec δ y N (N + 1) le_rfl (n + 1) hn,
      Nat.sub_self]
    refine mkV_congr fun p => ?_
    rw [pick_mkV, pick_scat, OR_succ]
    simp only [pick_mkV, Vector.getElem_ofFn]

theorem perm_reverse_wordsOf (N : ℕ) : ((wordsOf N).map List.reverse).Perm (wordsOf N) := by
  have hn : ((wordsOf N).map List.reverse).Nodup :=
    (Auto.nodup_wordsOf N).map List.reverse_injective
  refine (List.perm_ext_iff_of_nodup hn (Auto.nodup_wordsOf N)).2 fun w => ?_
  simp only [List.mem_map, mem_wordsOf]
  constructor
  · rintro ⟨v, ⟨hv, hs⟩, rfl⟩
    exact ⟨fun x hx => hv x (List.mem_reverse.mp hx), by rw [List.sum_reverse, hs]⟩
  · rintro ⟨hw, hs⟩
    exact ⟨w.reverse, ⟨fun x hx => hw x (List.mem_reverse.mp hx), by rw [List.sum_reverse, hs]⟩,
      List.reverse_reverse w⟩

/-- **The transposed programme is correct**: `totalR` is the sum over `E_N` of the weights of the reversed
words. -/
theorem totalR_eq (fv : Fin (s + 1) → R) (N : ℕ) :
    CrankFast.totalR δ y fv N =
      (((wordsOf N).filter fun w => !ordered w).map fun w => wt δ y fv 0 w.reverse).sum := by
  have h := sum_filter_split (fun w => wt δ y fv 0 w.reverse) ordered (wordsOf N)
  have hall : ((wordsOf N).map fun w => wt δ y fv 0 w.reverse).sum = SWs δ y fv 0 N := by
    rw [SWs, ← ((perm_reverse_wordsOf N).map (wt δ y fv 0)).sum_eq, List.map_map]
    rfl
  have ho : ∑ p, OR δ y N p * fv p = (((wordsOf N).filter ordered).map fun w => wt δ y fv 0 w.reverse).sum := by
    rw [← List.sum_toFinset (fun w => wt δ y fv 0 w.reverse) ((Auto.nodup_wordsOf N).filter _)]
    have hset : ((wordsOf N).filter ordered).toFinset = Auto.Oset N := by
      ext w; simp [Auto.Oset, Auto.Wf]
    rw [hset]
    simp only [OR, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [wt_lin δ y fv 0 w.reverse]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [CrankFast.totalR, swIter_spec, osIterR_spec δ y N N le_rfl, pick_mkV, List.sum_ofFn]
  simp only [pick_mkV]
  rw [ho, ← hall, h]
  ring

end RingR

end Crank.K125.AutoK
