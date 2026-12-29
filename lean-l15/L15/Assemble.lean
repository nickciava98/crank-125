import Mathlib
import L15.Table
import L15.Fft
/-! # L15: tables + DFT = character sums over the partitions -/
namespace L15
open Finset

theorem sum_fibers {β : Type} {R : Type*} [CommSemiring R] (ix : β → ℕ) (wt : β → R) (h : ℕ → R) (N : ℕ) :
    ∀ L : List β, (∀ a ∈ L, ix a < N) →
      ∑ y ∈ range N, ((L.filter (fun a => ix a = y)).map wt).sum * h y = (L.map (fun a => wt a * h (ix a))).sum
  | [], _ => by simp
  | a :: L, hL => by
    have ha := hL a (by simp)
    have ih := sum_fibers ix wt h N L (fun b hb => hL b (by simp [hb]))
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    rw [← ih]
    have : ∀ y ∈ range N, ((if ix a = y then a :: L.filter (fun a => ix a = y) else L.filter (fun a => ix a = y)).map
        wt).sum * h y = (if ix a = y then wt a * h y else 0) + ((L.filter (fun a => ix a = y)).map wt).sum * h y := by
      intro y _
      split <;> simp [add_mul]
    simp only [decide_eq_true_eq]
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq (range N) (ix a), if_pos (mem_range.mpr ha)]

/-- **Entry `b` of the DFT of table `t`**, as a character sum in `ZMod Q`. -/
theorem fft_table_entry {β : Type} (Q w K D : ℕ) (wp : Array ℕ) (hQ : 0 < Q)
    (hwp : ∀ e < 5, wp.getD e 0 = w ^ e % Q) (hw5 : w ^ 5 % Q = 1 % Q)
    (ix : β → ℕ) (wt : β → ℕ → ℕ) (L : List β) (hix : ∀ a ∈ L, ix a < 5 ^ D) (t : ℕ) (ht : t < K) (b : ℕ)
    (hb : b < 5 ^ D) :
    (((fft Q wp D ((L.foldl (stepT Q K (fun a _ => ix a) wt) (Array.replicate K (Array.replicate (5 ^ D) 0))).getD t #[])).getD b 0 :
      ℕ) : ZMod Q) = (L.map (fun a => (wt a t : ZMod Q) * (w : ZMod Q) ^ dot D b (ix a))).sum := by
  have hacc := fold_stepT Q K (5 ^ D) (fun a _ => ix a) wt hQ L (Array.replicate K (Array.replicate (5 ^ D) 0))
    (by simp) (fun t ht => by simp [Array.getD_eq_getD_getElem?, ht])
    (fun t ht y hy => by simp [Array.getD_eq_getD_getElem?, ht, hy, hQ])
  rw [fft_spec Q w wp hwp hw5 D _ b hb]
  push_cast [ZMod.natCast_mod]
  rw [sum_congr rfl (fun y hy => by rw [((hacc.2 t ht).2 y (mem_range.mp hy))])]
  push_cast [ZMod.natCast_mod]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ht, ite_true, Option.getD_some]
  rw [← sum_fibers ix (fun a => (wt a t : ZMod Q)) (fun y => (w : ZMod Q) ^ dot D b y) (5 ^ D) L hix]
  apply sum_congr rfl
  intro y hy
  simp [mem_range.mp hy, List.map_map, Function.comp_def]

/-- `fft_table_entry` with an index that depends on the table. -/
theorem fft_table_entry' {β : Type} (Q w K D : ℕ) (wp : Array ℕ) (hQ : 0 < Q)
    (hwp : ∀ e < 5, wp.getD e 0 = w ^ e % Q) (hw5 : w ^ 5 % Q = 1 % Q)
    (ix : β → ℕ → ℕ) (wt : β → ℕ → ℕ) (L : List β) (t : ℕ) (hix : ∀ a ∈ L, ix a t < 5 ^ D) (ht : t < K) (b : ℕ)
    (hb : b < 5 ^ D) :
    (((fft Q wp D ((L.foldl (stepT Q K ix wt) (Array.replicate K (Array.replicate (5 ^ D) 0))).getD t #[])).getD b 0 :
      ℕ) : ZMod Q) = (L.map (fun a => (wt a t : ZMod Q) * (w : ZMod Q) ^ dot D b (ix a t))).sum := by
  have hacc := fold_stepT Q K (5 ^ D) ix wt hQ L (Array.replicate K (Array.replicate (5 ^ D) 0))
    (by simp) (fun t ht => by simp [Array.getD_eq_getD_getElem?, ht])
    (fun t ht y hy => by simp [Array.getD_eq_getD_getElem?, ht, hy, hQ])
  rw [fft_spec Q w wp hwp hw5 D _ b hb]
  push_cast [ZMod.natCast_mod]
  rw [sum_congr rfl (fun y hy => by rw [((hacc.2 t ht).2 y (mem_range.mp hy))])]
  push_cast [ZMod.natCast_mod]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ht, ite_true, Option.getD_some]
  rw [← sum_fibers (fun a => ix a t) (fun a => (wt a t : ZMod Q)) (fun y => (w : ZMod Q) ^ dot D b y) (5 ^ D) L hix]
  apply sum_congr rfl
  intro y hy
  simp [mem_range.mp hy, List.map_map, Function.comp_def]

end L15
