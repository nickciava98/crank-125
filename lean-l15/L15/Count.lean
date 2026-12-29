import Mathlib
import L15.Lev25
import L15Fast.Count
/-! # Equidistribution mod 125 forces uniform counts mod 25; the counts of `counts25` -/
namespace L15
open Finset

theorem card_res25 : ∀ y < 25, ((range 125).filter (fun r => r % 25 = y)).card = 5 := by decide

theorem equi_mod25 (h g : List ℕ → ℤ) (P : Finset (List ℕ)) (hE : Equi h P)
    (hg : ∀ x ∈ P, g x ≡ h x [ZMOD 25]) (y : ℕ) (hy : y < 25) :
    25 * (P.filter (fun x => g x % 25 = y)).card = P.card := by
  have e1 : P.filter (fun x => g x % 25 = y) = P.filter (fun x => h x % 25 = y) := by
    apply filter_congr; intro x hx; rw [hg x hx]
  rw [e1]
  set s := P.filter (fun x => h x % 25 = y)
  set t := (range 125).filter (fun r => r % 25 = y)
  have hmod : ∀ z : ℤ, z % 25 = (z % 125) % 25 := fun z => (Int.emod_emod_of_dvd z (by norm_num)).symm
  have hmaps : ∀ x ∈ s, (fun x => (h x % 125).toNat) x ∈ t := by
    intro x hx
    simp only [s, mem_filter] at hx
    simp only [t, mem_filter, mem_range]
    have h0 := Int.emod_nonneg (h x) (by norm_num : (125 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos (h x) (by norm_num : (0 : ℤ) < 125)
    have h2 := hmod (h x)
    omega
  have hfib := card_eq_sum_card_fiberwise hmaps
  have hfib' : ∀ r ∈ t, (s.filter (fun x => (h x % 125).toNat = r)).card = (P.filter (fun x => h x % 125 = r)).card := by
    intro r hr
    simp only [t, mem_filter, mem_range] at hr
    congr 1
    ext x
    simp only [s, mem_filter]
    have h0 := Int.emod_nonneg (h x) (by norm_num : (125 : ℤ) ≠ 0)
    have h2 := hmod (h x)
    constructor
    · rintro ⟨⟨hx, _⟩, h3⟩; exact ⟨hx, by omega⟩
    · rintro ⟨hx, h3⟩; exact ⟨⟨hx, by omega⟩, by omega⟩
  have hsum : 125 * s.card = 5 * P.card := by
    rw [hfib, mul_sum, sum_congr rfl (fun r hr => by rw [hfib' r hr])]
    rw [sum_congr rfl (fun r hr => hE r (mem_range.mpr (by simp only [t, mem_filter, mem_range] at hr; exact hr.1))),
      sum_const, smul_eq_mul, card_res25 y hy]
  omega

theorem foldl_range_sumZ (f : ℕ → ℤ) : ∀ m c, (List.range m).foldl (fun a k => a + f k) c = c + ∑ k ∈ range m, f k
  | 0, c => by simp
  | m + 1, c => by rw [List.range_succ, List.foldl_append, foldl_range_sumZ f m c, sum_range_succ]; simp [add_assoc]

/-- The candidate vector as a function. -/
def cvec (c : List ℕ) (k : Fin 15) : ℤ := (c.getD k.val 0 : ℤ)

theorem dotC_eq (c : List ℕ) (l : List ℕ) : (dotC c (S l) : ℤ) = sa (cvec c) l % 25 := by
  simp only [dotC, foldl_range_sumZ, zero_add]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  rw [← Fin.sum_univ_eq_sum_range (fun k => (c.getD k 0 : ℤ) * (S l).getD k 0) 15]
  rfl

theorem card_filter_toFinset (l : List (List ℕ)) (hl : l.Nodup) (p : List ℕ → Prop) [DecidablePred p] :
    ((l.toFinset).filter p).card = (l.filter (fun x => decide (p x))).length := by
  rw [← List.toFinset_card_of_nodup (hl.filter _), List.toFinset_filter]
  simp only [decide_eq_true_eq]

theorem counts25_entry (n : ℕ) (cands : Array (List ℕ)) (t : ℕ) (ht : t < cands.size) (y : ℕ) (hy : y < 25) :
    ((counts25 n cands).getD t #[]).getD y 0 =
      ((Pn n).filter (fun l => sa (cvec (cands.getD t [])) l % 25 = y)).card % Qp := by
  have heq : counts25 n cands = ((gen n n n).map S).foldl
      (stepT Qp cands.size (fun v t => dotC (cands.getD t []) v) (fun _ _ => 1))
      (Array.replicate cands.size (Array.replicate 25 0)) := by
    rw [counts25, foldGen_eq, List.foldl_map]
    congr 1
    funext acc l
    rw [fold_S]
    rfl
  rw [heq]
  have hf := (fold_stepT Qp cands.size 25 (fun v t => dotC (cands.getD t []) v) (fun _ _ => 1) (by decide)
    ((gen n n n).map S) (Array.replicate cands.size (Array.replicate 25 0)) (by simp)
    (by intro t ht; simp [Array.getD, ht]) (by intro t ht y hy; simp [Array.getD, ht, hy]; decide)).2 t ht
  rw [hf.2 y hy]
  have h0 : ((Array.replicate cands.size (Array.replicate 25 0)).getD t #[]).getD y 0 = 0 := by simp [Array.getD, ht, hy]
  rw [h0, zero_add, List.filter_map, List.map_map, Pn, card_filter_toFinset _ (nodup_gen n n n)]
  congr 1
  simp only [Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  congr 1
  apply List.filter_congr
  intro l _
  simp only [decide_eq_decide]
  rw [← Int.ofNat_inj, dotC_eq]

end L15
