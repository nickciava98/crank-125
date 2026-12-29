import Mathlib
/-! Copy of `lean/Crank/K125/LemmaN.lean` (same namespace), so that `lean-pi` can use Lemma N; round 77.

# K125: Lemma N (necklaces of one size, second moment)

For `m : Fin 5 → ℕ` with `∑ mᵢ = k`, `∑ i mᵢ ≡ 0` and some `mᵢ = 0` (canonical representative of a necklace of `k`
parts), the second moment `Q(m) = ∑ i² mᵢ (mod 5)` is uniform up to an excess `e_{k mod 5}` when `5 ∤ k`. -/
namespace Crank.K125.LemmaN

open Finset

abbrev Tup := Fin 5 → ℕ

def wA (m : Tup) : ZMod 5 := ∑ i : Fin 5, ((i : ℕ) : ZMod 5) * (m i : ZMod 5)
def wB (m : Tup) : ZMod 5 := ∑ i : Fin 5, ((i : ℕ) : ZMod 5) ^ 2 * (m i : ZMod 5)

def cnt (k : ℕ) (b : ZMod 5) : ℕ :=
  #{m ∈ Nat.antidiagonalTuple 5 k | wA m = 0 ∧ wB m = b}

def cnt0 (k : ℕ) (b : ZMod 5) : ℕ :=
  #{m ∈ Nat.antidiagonalTuple 5 k | (∃ i, m i = 0) ∧ wA m = 0 ∧ wB m = b}

/-- Excess `e_ρ(b)` of Lemma N. -/
def exc : ℕ → ZMod 5 → ℤ
  | 1, b => if b = 0 then 1 else 0
  | 4, b => if b = 0 then -1 else 0
  | 2, b => if b = 0 ∨ b = 2 ∨ b = 3 then 1 else 0
  | 3, b => if b = 1 ∨ b = 4 then 1 else 0
  | _, _ => 0

/-- Residue vectors. -/
def R : Finset Tup := Fintype.piFinset fun _ => range 5

def dd (σ : ℕ) (b : ZMod 5) : ℕ := #{r ∈ R | ∑ i, r i = σ ∧ wA r = 0 ∧ wB r = b}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table (ρ : ℕ) (hρ : ρ ∈ ({1, 2, 3, 4} : Finset ℕ)) (b : ZMod 5) (t : ℕ) (ht : t < 4) :
    (dd (ρ + 5 * t) b : ℤ) - dd (ρ + 5 * t) 0 = (exc ρ b - exc ρ 0) * ((-1) ^ t * (Nat.choose 3 t)) := by
  simp only [mem_insert, mem_singleton] at hρ
  interval_cases t <;> rcases hρ with rfl | rfl | rfl | rfl <;> fin_cases b <;> decide +kernel

lemma binom (q : ℕ) :
    ((q + 4).choose 4 : ℤ) - 3 * (q + 3).choose 4 + 3 * (q + 2).choose 4 - (q + 1).choose 4 = q + 1 := by
  have p4 : ∀ n : ℕ, ((n + 1).choose 4 : ℤ) = n.choose 3 + n.choose 4 := fun n => by
    rw [Nat.choose_succ_succ']; push_cast; ring
  have p3 : ∀ n : ℕ, ((n + 1).choose 3 : ℤ) = n.choose 2 + n.choose 3 := fun n => by
    rw [Nat.choose_succ_succ']; push_cast; ring
  have p2 : ∀ n : ℕ, ((n + 1).choose 2 : ℤ) = n.choose 1 + n.choose 2 := fun n => by
    rw [Nat.choose_succ_succ']; push_cast; ring
  have e1 := p4 (q + 3); have e2 := p4 (q + 2); have e3 := p4 (q + 1)
  have f1 := p3 (q + 2); have f2 := p3 (q + 1)
  have g1 := p2 (q + 1)
  simp only [Nat.choose_one_right] at g1
  push_cast at *
  linarith


lemma card_tuple (s : ℕ) : #(Nat.antidiagonalTuple 5 s) = (s + 4).choose 4 := by
  rw [← Finset.piAntidiag_univ_fin_eq_antidiagonalTuple, ← Finset.map_sym_eq_piAntidiag, card_map,
    Finset.sym_univ, card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show 5 + s - 1 = s + 4 by omega, Nat.choose_symm_add]

lemma wA_mod (m : Tup) : wA m = wA (fun i => m i % 5) := by simp [wA, ZMod.natCast_mod]
lemma wB_mod (m : Tup) : wB m = wB (fun i => m i % 5) := by simp [wB, ZMod.natCast_mod]

lemma sum_div_mod (m : Tup) : ∑ i, m i = 5 * ∑ i, m i / 5 + ∑ i, m i % 5 := by
  rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => (Nat.div_add_mod _ _).symm

lemma fiber (k : ℕ) (b : ZMod 5) (r : Tup) (hr : r ∈ R) :
    #{m ∈ {m ∈ Nat.antidiagonalTuple 5 k | wA m = 0 ∧ wB m = b} | (fun i => m i % 5) = r} =
      if wA r = 0 ∧ wB r = b ∧ ∑ i, r i ≤ k ∧ (k - ∑ i, r i) % 5 = 0
      then ((k - ∑ i, r i) / 5 + 4).choose 4 else 0 := by
  have hr5 : ∀ i, r i < 5 := by simpa [R, Fintype.mem_piFinset] using hr
  split_ifs with hc
  · obtain ⟨h1, h2, h3, h4⟩ := hc
    rw [← card_tuple]
    have inj : Function.Injective (fun (a : Tup) => fun i => 5 * a i + r i) := by
      intro a a' h; funext i; have := congrFun h i; simp at this; omega
    rw [← card_image_of_injective (Nat.antidiagonalTuple 5 _) inj]
    congr 1; ext m
    rw [mem_filter, mem_filter, Finset.Nat.mem_antidiagonalTuple, mem_image]
    constructor
    · rintro ⟨⟨hk, ha, hb⟩, hm⟩
      have hs : ∀ i, m i % 5 = r i := fun i => congrFun hm i
      have hsum : ∑ i, m i % 5 = ∑ i, r i := sum_congr rfl fun i _ => hs i
      refine ⟨fun i => m i / 5, ?_, ?_⟩
      · rw [Finset.Nat.mem_antidiagonalTuple]; have := sum_div_mod m; omega
      · funext i; show 5 * (m i / 5) + r i = m i; have := Nat.div_add_mod (m i) 5; have := hs i; omega
    · rintro ⟨a, ha, hm⟩
      rw [Finset.Nat.mem_antidiagonalTuple] at ha
      subst hm
      have hmod : (fun i => (5 * a i + r i) % 5) = r := by
        funext i; simp [Nat.add_mod, Nat.mod_eq_of_lt (hr5 i)]
      refine ⟨⟨?_, ?_, ?_⟩, hmod⟩
      · rw [sum_add_distrib, ← mul_sum, ha]; omega
      · rw [wA_mod, hmod, h1]
      · rw [wB_mod, hmod, h2]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro m hm hmr
    simp only [mem_filter, Finset.Nat.mem_antidiagonalTuple] at hm
    obtain ⟨hk, ha, hb⟩ := hm
    apply hc
    have hs : ∀ i, m i % 5 = r i := fun i => congrFun hmr i
    have hsum : ∑ i, m i % 5 = ∑ i, r i := sum_congr rfl fun i _ => hs i
    have := sum_div_mod m
    refine ⟨by rw [← hmr, ← wA_mod, ha], by rw [← hmr, ← wB_mod, hb], by omega, by omega⟩

lemma decomp (k : ℕ) (b : ZMod 5) :
    cnt k b = ∑ r ∈ R, if wA r = 0 ∧ wB r = b ∧ ∑ i, r i ≤ k ∧ (k - ∑ i, r i) % 5 = 0
      then ((k - ∑ i, r i) / 5 + 4).choose 4 else 0 := by
  rw [cnt, card_eq_sum_card_fiberwise (f := fun m i => m i % 5) (t := R)]
  · exact sum_congr rfl fun r hr => fiber k b r hr
  · intro m _; simp [R, Nat.mod_lt]

lemma sumI : (∑ i : Fin 5, ((i : ℕ) : ZMod 5)) = 0 := by decide
lemma sumI2 : (∑ i : Fin 5, ((i : ℕ) : ZMod 5) ^ 2) = 0 := by decide

lemma wA_succ (m : Tup) : wA (fun i => m i + 1) = wA m := by
  simp only [wA]; push_cast; simp only [mul_add, mul_one, sum_add_distrib, sumI, add_zero]
lemma wB_succ (m : Tup) : wB (fun i => m i + 1) = wB m := by
  simp only [wB]; push_cast; simp only [mul_add, mul_one, sum_add_distrib, sumI2, add_zero]

lemma split0 (k : ℕ) (b : ZMod 5) :
    cnt k b = cnt0 k b + if 5 ≤ k then cnt (k - 5) b else 0 := by
  rw [cnt, ← card_filter_add_card_filter_not (fun m : Tup => ∃ i, m i = 0), filter_filter, filter_filter]
  congr 1
  · rw [cnt0]; congr 1; ext m; simp only [mem_filter]; tauto
  · split_ifs with h5
    · rw [cnt]
      have inj : Function.Injective (fun (a : Tup) => fun i => a i + 1) := by
        intro a a' h; funext i; have := congrFun h i; simpa using this
      rw [← card_image_of_injective ({m ∈ Nat.antidiagonalTuple 5 (k - 5) | wA m = 0 ∧ wB m = b}) inj]
      congr 1; ext m
      rw [mem_filter, Finset.Nat.mem_antidiagonalTuple, mem_image, not_exists]
      constructor
      · rintro ⟨hk, ⟨ha, hb⟩, hz⟩
        have hm1 : (fun i => (m i - 1) + 1) = m := funext fun i => by have := hz i; omega
        refine ⟨fun i => m i - 1, ?_, hm1⟩
        rw [mem_filter, Finset.Nat.mem_antidiagonalTuple]
        refine ⟨?_, by rw [← wA_succ, hm1, ha], by rw [← wB_succ, hm1, hb]⟩
        have hs : ∑ i, m i = ∑ i, (m i - 1) + 5 := by
          conv_lhs => rw [← hm1]
          rw [sum_add_distrib]; simp
        omega
      · rintro ⟨a, ha, hm⟩
        rw [mem_filter, Finset.Nat.mem_antidiagonalTuple] at ha
        obtain ⟨ha, hA, hB⟩ := ha
        subst hm
        refine ⟨?_, ⟨by rw [wA_succ, hA], by rw [wB_succ, hB]⟩, fun i => by simp⟩
        rw [sum_add_distrib]; simp; omega
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro m hm hn
      simp only [Finset.Nat.mem_antidiagonalTuple, not_exists] at hm hn
      have : ∀ i ∈ (univ : Finset (Fin 5)), 1 ≤ m i := fun i _ => by have := hn.2 i; omega
      have := card_nsmul_le_sum univ (fun i => m i) 1 this
      simp at this; omega

def G (k σ : ℕ) : ℕ := if σ ≤ k ∧ (k - σ) % 5 = 0 then ((k - σ) / 5 + 4).choose 4 else 0

lemma sumR_le (r : Tup) (hr : r ∈ R) : ∑ i, r i < 21 := by
  have hr5 : ∀ i, r i < 5 := by simpa [R, Fintype.mem_piFinset] using hr
  have : ∑ i, r i ≤ ∑ _i : Fin 5, 4 := sum_le_sum fun i _ => by have := hr5 i; omega
  simp at this; omega

lemma decomp' (k : ℕ) (b : ZMod 5) : cnt k b = ∑ σ ∈ range 21, dd σ b * G k σ := by
  rw [decomp, ← sum_fiberwise_of_maps_to (g := fun r => ∑ i, r i) (t := range 21)
    (fun r hr => mem_range.2 (sumR_le r hr))]
  refine sum_congr rfl fun σ _ => ?_
  have : ∀ r ∈ {r ∈ R | ∑ i, r i = σ},
      (if wA r = 0 ∧ wB r = b ∧ ∑ i, r i ≤ k ∧ (k - ∑ i, r i) % 5 = 0
        then ((k - ∑ i, r i) / 5 + 4).choose 4 else 0) =
      if wA r = 0 ∧ wB r = b then G k σ else 0 := by
    intro r hr
    rw [mem_filter] at hr
    rw [hr.2, G]
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [sum_congr rfl this, ← sum_filter, sum_const, smul_eq_mul, filter_filter, dd]

lemma split_sum (F : ℕ → ℤ) (ρ : ℕ) (hρ : ρ ∈ ({1, 2, 3, 4} : Finset ℕ))
    (hF : ∀ σ, σ % 5 ≠ ρ → F σ = 0) :
    ∑ σ ∈ range 21, F σ = F ρ + F (ρ + 5) + F (ρ + 10) + F (ρ + 15) := by
  simp only [mem_insert, mem_singleton] at hρ
  rcases hρ with rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [sum_range_succ, sum_range_zero, hF, zero_add, add_zero]

lemma G_res (q ρ σ : ℕ) (hρ : ρ < 5) (h : σ % 5 ≠ ρ) : G (5 * q + ρ) σ = 0 := by
  rw [G]; split_ifs <;> omega

lemma G_val (q ρ t : ℕ) (_hρ : ρ < 5) (ht : t < 4) : G (5 * q + ρ) (ρ + 5 * t) = (q + 4 - t).choose 4 := by
  rw [G]
  split_ifs with h
  · congr 1; omega
  · rw [Nat.choose_eq_zero_of_lt]; omega

theorem cnt_diff (q ρ : ℕ) (hρ : ρ ∈ ({1, 2, 3, 4} : Finset ℕ)) (b : ZMod 5) :
    (cnt (5 * q + ρ) b : ℤ) - cnt (5 * q + ρ) 0 = (exc ρ b - exc ρ 0) * (q + 1) := by
  have hρ5 : ρ < 5 := by simp only [mem_insert, mem_singleton] at hρ; omega
  rw [decomp', decomp']
  push_cast
  rw [← sum_sub_distrib]
  rw [split_sum (fun σ => (dd σ b : ℤ) * G (5 * q + ρ) σ - dd σ 0 * G (5 * q + ρ) σ) ρ hρ
    (fun σ h => by simp [G_res q ρ σ hρ5 h])]
  have g0 := G_val q ρ 0 hρ5 (by norm_num)
  have g1 := G_val q ρ 1 hρ5 (by norm_num)
  have g2 := G_val q ρ 2 hρ5 (by norm_num)
  have g3 := G_val q ρ 3 hρ5 (by norm_num)
  have t0 := table ρ hρ b 0 (by norm_num)
  have t1 := table ρ hρ b 1 (by norm_num)
  have t2 := table ρ hρ b 2 (by norm_num)
  have t3 := table ρ hρ b 3 (by norm_num)
  simp only [mul_zero, add_zero, mul_one] at g0 g1 g2 g3 t0 t1 t2 t3
  rw [show ρ + 5 * 2 = ρ + 10 by ring] at g2 t2
  rw [show ρ + 5 * 3 = ρ + 15 by ring] at g3 t3
  rw [g0, g1, g2, g3]
  rw [show q + 4 - 1 = q + 3 by omega, show q + 4 - 2 = q + 2 by omega, show q + 4 - 3 = q + 1 by omega]
  have hb := binom q
  simp only [show Nat.choose 3 0 = 1 from rfl, show Nat.choose 3 1 = 3 from rfl, show Nat.choose 3 2 = 3 from rfl,
    show Nat.choose 3 3 = 1 from rfl, Nat.cast_ofNat, Nat.cast_one] at t0 t1 t2 t3
  linear_combination (↑((q + 4).choose 4) : ℤ) * t0 + (↑((q + 3).choose 4) : ℤ) * t1
    + (↑((q + 2).choose 4) : ℤ) * t2 + (↑((q + 1).choose 4) : ℤ) * t3 + (exc ρ b - exc ρ 0) * hb

/-- **Lemma N.** On canonical necklace representatives of `k` parts (`5 ∤ k`), `Q(m)` has the distribution
"uniform plus `e_{k mod 5}`": the count of each value `b`, minus `exc (k % 5) b`, does not depend on `b`. -/
theorem lemmaN (k : ℕ) (hk : k % 5 ≠ 0) (b : ZMod 5) :
    (cnt0 k b : ℤ) - exc (k % 5) b = cnt0 k 0 - exc (k % 5) 0 := by
  have hρ : k % 5 ∈ ({1, 2, 3, 4} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have hk' : k = 5 * (k / 5) + k % 5 := (Nat.div_add_mod k 5).symm
  have e1 := split0 k b
  have e2 := split0 k 0
  have d1 := cnt_diff (k / 5) (k % 5) hρ b
  rw [← hk'] at d1
  split_ifs at e1 e2 with h5
  · have d2 := cnt_diff (k / 5 - 1) (k % 5) hρ b
    rw [show 5 * (k / 5 - 1) + k % 5 = k - 5 by omega] at d2
    have : ((k / 5 - 1 : ℕ) : ℤ) = (k / 5 : ℕ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ k / 5)]; ring
    rw [this] at d2
    have e1' : (cnt k b : ℤ) = cnt0 k b + cnt (k - 5) b := by exact_mod_cast e1
    have e2' : (cnt k 0 : ℤ) = cnt0 k 0 + cnt (k - 5) 0 := by exact_mod_cast e2
    linear_combination d1 - d2 - e1' + e2'
  · have hq : k / 5 = 0 := by omega
    rw [hq] at d1
    have e1' : (cnt k b : ℤ) = cnt0 k b := by exact_mod_cast e1
    have e2' : (cnt k 0 : ℤ) = cnt0 k 0 := by exact_mod_cast e2
    push_cast at d1
    linear_combination d1 - e1' + e2'

/- Non-vacuity and agreement with the enumeration (`k62/lemmaN.py`): counts of `Q(m) = 0..4` for `k = 6, 7, 13`. -/
set_option maxRecDepth 100000 in
example : [cnt0 6 0, cnt0 6 1, cnt0 6 2, cnt0 6 3, cnt0 6 4] = [9, 8, 8, 8, 8] := by decide +kernel
set_option maxRecDepth 100000 in
example : [cnt0 7 0, cnt0 7 1, cnt0 7 2, cnt0 7 3, cnt0 7 4] = [13, 12, 13, 13, 12] := by decide +kernel
set_option maxRecDepth 100000 in
example : [cnt0 13 0, cnt0 13 1, cnt0 13 2, cnt0 13 3, cnt0 13 4] = [75, 76, 75, 75, 76] := by decide +kernel

end Crank.K125.LemmaN

#print axioms Crank.K125.LemmaN.lemmaN
