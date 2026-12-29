import Mathlib
import Pi.Delta
/-! # GKS 1990, Bijection 2: the 5-cores and their charge vectors

A partition is a Mathlib `YoungDiagram`. With `r ≥ ℓ(μ)` beads, `β_i = μ_i + r − 1 − i` (`i < r`, 0-indexed) is the
β-set of the article (`B` beads at `λ_j − j + B`). We prove:
* `isCore_iff_flush`: `μ` has no hook of length divisible by `t` iff its β-set is closed under `b ↦ b − t`
  (every bead has a bead `t` places above it); `isCoreExact_iff_flush`: the same with "no hook of length `t`".
* `size2_Phi`: for a 5-core, `2|μ| = size2 (Φ μ)` with `Φ μ` the charges `n_a = #(beads on runner a) − r/5`.
* `Phi_charge`: the charges do not depend on the number of beads `r = 5m ≥ ℓ(μ)` (article: `B = 5⌈ℓ/5⌉`).
* `Phi_bijective`, `coreEquiv`: `Φ` is a bijection from the 5-cores onto `C4` (vectors `c` with `Σ cᵢ = 0`). -/
namespace Abacus

open Finset YoungDiagram

/-- Hook length of the cell `(i, j)`. -/
def hook (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := (μ.rowLen c.1 - c.2) + (μ.colLen c.2 - c.1) - 1

/-- No hook length divisible by `t`. -/
def IsCore (t : ℕ) (μ : YoungDiagram) : Prop := ∀ c ∈ μ, ¬ t ∣ hook μ c

/-- No hook of length `t`. -/
def IsCoreExact (t : ℕ) (μ : YoungDiagram) : Prop := ∀ c ∈ μ, hook μ c ≠ t

def beta (μ : YoungDiagram) (r i : ℕ) : ℕ := μ.rowLen i + (r - 1 - i)

def betaSet (μ : YoungDiagram) (r : ℕ) : Finset ℕ := (range r).image (beta μ r)

def Flush (t : ℕ) (B : Finset ℕ) : Prop := ∀ b ∈ B, t ≤ b → b - t ∈ B

variable {μ : YoungDiagram} {r : ℕ}

lemma rowLen_eq_zero {i : ℕ} (hi : μ.colLen 0 ≤ i) : μ.rowLen i = 0 := by
  by_contra h
  have h1 : (i, 0) ∈ μ := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
  have h2 := mem_iff_lt_colLen.1 h1
  omega

lemma colLen_le (hr : μ.colLen 0 ≤ r) (j : ℕ) : μ.colLen j ≤ r :=
  (μ.colLen_anti 0 j (Nat.zero_le j)).trans hr

lemma beta_anti {i k : ℕ} (hik : i ≤ k) (hk : k < r) : beta μ r k ≤ beta μ r i := by
  have := μ.rowLen_anti i k hik
  unfold beta; omega

lemma beta_lt {i k : ℕ} (hik : i < k) (hk : k < r) : beta μ r k < beta μ r i := by
  have := μ.rowLen_anti i k hik.le
  unfold beta; omega

lemma beta_injOn : Set.InjOn (beta μ r) (range r : Set ℕ) := by
  intro i hi k hk h
  simp only [coe_range, Set.mem_Iio] at hi hk
  rcases lt_trichotomy i k with h' | h' | h'
  · exact absurd h (beta_lt h' hk).ne'
  · exact h'
  · exact absurd h (beta_lt h' hi).ne

lemma card_betaSet : (betaSet μ r).card = r := by
  rw [betaSet, card_image_of_injOn beta_injOn, card_range]

lemma mem_betaSet {b : ℕ} : b ∈ betaSet μ r ↔ ∃ i < r, beta μ r i = b := by
  simp [betaSet]

lemma beta_ne (hr : μ.colLen 0 ≤ r) (j k : ℕ) (hk : k < r) : beta μ r k ≠ r + j - μ.colLen j := by
  have hc := colLen_le hr j
  by_cases h : k < μ.colLen j
  · have h1 : j < μ.rowLen k := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 h)
    unfold beta; omega
  · have h1 : ¬ j < μ.rowLen k := fun h1 => h (mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h1))
    unfold beta; omega

lemma hole_not_mem (hr : μ.colLen 0 ≤ r) (j : ℕ) : r + j - μ.colLen j ∉ betaSet μ r := by
  rw [mem_betaSet]
  rintro ⟨k, hk, h⟩
  exact beta_ne hr j k hk h

lemma mem_of_hole_lt (hr : μ.colLen 0 ≤ r) {i j : ℕ} (hi : i < r)
    (h : r + j - μ.colLen j < beta μ r i) : (i, j) ∈ μ := by
  have hc := colLen_le hr j
  by_contra hn
  have h1 : ¬ j < μ.rowLen i := fun h1 => hn (mem_iff_lt_rowLen.2 h1)
  have h2 : ¬ i < μ.colLen j := fun h2 => hn (mem_iff_lt_colLen.2 h2)
  unfold beta at h; omega

lemma beta_sub_hook (hr : μ.colLen 0 ≤ r) {i j : ℕ} (h : (i, j) ∈ μ) :
    hook μ (i, j) ≤ beta μ r i ∧ beta μ r i - hook μ (i, j) = r + j - μ.colLen j ∧
      1 ≤ hook μ (i, j) ∧ i < r := by
  have h1 := mem_iff_lt_rowLen.1 h
  have h2 := mem_iff_lt_colLen.1 h
  have hc := colLen_le hr j
  unfold beta hook; dsimp only; omega

lemma hole_exists (hr : μ.colLen 0 ≤ r) {c i : ℕ} (hi : i < r) (hc : c ∉ betaSet μ r)
    (hci : c < beta μ r i) : ∃ j, c = r + j - μ.colLen j := by
  have hsub : betaSet μ r ⊆ range (r + μ.rowLen 0) := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := mem_betaSet.1 hb
    have := μ.rowLen_anti 0 k (Nat.zero_le k)
    rw [mem_range]; unfold beta; omega
  let g : ℕ → ℕ := fun j => r + j - μ.colLen j
  have gmono : StrictMono g := by
    intro a b hab
    have := μ.colLen_anti a b hab.le
    have := colLen_le hr a
    have := colLen_le hr b
    simp only [g]; omega
  have hT : (range (μ.rowLen 0)).image g ⊆ range (r + μ.rowLen 0) \ betaSet μ r := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    rw [mem_range] at hj
    rw [mem_sdiff, mem_range]
    exact ⟨by simp only [g]; omega, hole_not_mem hr j⟩
  have hcard : (range (r + μ.rowLen 0) \ betaSet μ r).card ≤ ((range (μ.rowLen 0)).image g).card := by
    rw [card_sdiff_of_subset hsub, card_range, card_betaSet, card_image_of_injective _ gmono.injective,
      card_range]
    omega
  have heq := eq_of_subset_of_card_le hT hcard
  have hcm : c ∈ range (r + μ.rowLen 0) \ betaSet μ r := by
    rw [mem_sdiff, mem_range]
    refine ⟨?_, hc⟩
    have := μ.rowLen_anti 0 i (Nat.zero_le i)
    unfold beta at hci; omega
  rw [← heq, mem_image] at hcm
  obtain ⟨j, -, hj⟩ := hcm
  exact ⟨j, hj.symm⟩

lemma flush_iter {t : ℕ} {B : Finset ℕ} (hB : Flush t B) {b : ℕ} (hb : b ∈ B) :
    ∀ s, t * s ≤ b → b - t * s ∈ B := by
  intro s
  induction s with
  | zero => intro _; simpa using hb
  | succ s ih =>
    intro hs
    have e : t * (s + 1) = t * s + t := by ring
    rw [e] at hs ⊢
    have hm := ih (by omega)
    have := hB _ hm (by omega)
    rwa [show b - t * s - t = b - (t * s + t) by omega] at this

lemma flush_of_isCoreExact (hr : μ.colLen 0 ≤ r) {t : ℕ} (ht : 1 ≤ t) (h : IsCoreExact t μ) :
    Flush t (betaSet μ r) := by
  intro b hb htb
  by_contra hn
  obtain ⟨i, hi, rfl⟩ := mem_betaSet.1 hb
  obtain ⟨j, hj⟩ := hole_exists hr hi hn (by omega)
  have hmem := mem_of_hole_lt hr hi (by rw [← hj]; omega)
  obtain ⟨h1, h2, h3, -⟩ := beta_sub_hook hr hmem
  exact h _ hmem (by omega)

lemma isCore_of_flush (hr : μ.colLen 0 ≤ r) {t : ℕ} (h : Flush t (betaSet μ r)) : IsCore t μ := by
  rintro ⟨i, j⟩ hmem ⟨q, hq⟩
  obtain ⟨h1, h2, -, hir⟩ := beta_sub_hook hr hmem
  have hb : beta μ r i ∈ betaSet μ r := mem_betaSet.2 ⟨i, hir, rfl⟩
  have := flush_iter h hb q (by rw [← hq]; exact h1)
  rw [← hq, h2] at this
  exact hole_not_mem hr j this

lemma isCoreExact_of_isCore {t : ℕ} (h : IsCore t μ) : IsCoreExact t μ :=
  fun c hc he => h c hc (he ▸ dvd_refl t)

/-- A partition is a `t`-core (no hook length divisible by `t`) iff its β-set is flush. -/
theorem isCore_iff_flush (hr : μ.colLen 0 ≤ r) {t : ℕ} (ht : 1 ≤ t) :
    IsCore t μ ↔ Flush t (betaSet μ r) :=
  ⟨fun h => flush_of_isCoreExact hr ht (isCoreExact_of_isCore h), isCore_of_flush hr⟩

/-- The same with "no hook of length exactly `t`". -/
theorem isCoreExact_iff_flush (hr : μ.colLen 0 ≤ r) {t : ℕ} (ht : 1 ≤ t) :
    IsCoreExact t μ ↔ Flush t (betaSet μ r) :=
  ⟨flush_of_isCoreExact hr ht, fun h => isCoreExact_of_isCore (isCore_of_flush hr h)⟩

/-! ## Size -/

lemma list_sum_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma card_eq_sum (hr : μ.colLen 0 ≤ r) : μ.card = ∑ i ∈ range r, μ.rowLen i := by
  rw [← sum_rowLens_eq_card, rowLens, list_sum_range]
  refine sum_subset (range_subset_range.2 hr) ?_
  intro i _ hi
  rw [mem_range, not_lt] at hi
  exact rowLen_eq_zero hi

/-- `Σ β = |μ| + r(r − 1)/2`. -/
lemma sum_betaSet (hr : μ.colLen 0 ≤ r) : ∑ b ∈ betaSet μ r, b = μ.card + ∑ i ∈ range r, i := by
  rw [betaSet, sum_image beta_injOn, card_eq_sum hr]
  unfold beta
  rw [sum_add_distrib, sum_range_reflect (fun i => i) r]

/-! ## Runners of a flush β-set -/

/-- Number of beads on runner `a`. -/
def runner (B : Finset ℕ) (a : ℕ) : ℕ := (B.filter (fun b => b % 5 = a)).card

lemma downclosed_eq_range (J : Finset ℕ) (h : ∀ j ∈ J, ∀ j' ≤ j, j' ∈ J) : J = range J.card := by
  have hsub : J ⊆ range J.card := by
    intro j hj
    have : range (j + 1) ⊆ J := fun x hx => h j hj x (by rw [mem_range] at hx; omega)
    have := card_le_card this
    rw [card_range] at this
    rw [mem_range]; omega
  exact eq_of_subset_of_card_le hsub (by rw [card_range])

lemma flush_mem_iff {B : Finset ℕ} (hB : Flush 5 B) {a : ℕ} (ha : a < 5) (j : ℕ) :
    a + 5 * j ∈ B ↔ j < runner B a := by
  set J := (B.filter (fun b => b % 5 = a)).image (· / 5) with hJ
  have memJ : ∀ j, j ∈ J ↔ a + 5 * j ∈ B := by
    intro j
    rw [hJ, mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [mem_filter] at hb
      rw [show a + 5 * (b / 5) = b by omega]; exact hb.1
    · intro h
      exact ⟨a + 5 * j, mem_filter.2 ⟨h, by omega⟩, by omega⟩
  have hcard : J.card = runner B a := by
    rw [hJ, runner]
    apply card_image_of_injOn
    intro x hx y hy hxy
    simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
    simp only at hxy
    omega
  have hdown : ∀ j ∈ J, ∀ j' ≤ j, j' ∈ J := by
    intro j hj j' hj'
    rw [memJ] at hj ⊢
    have := flush_iter hB hj (j - j') (by
      have : 5 * (j - j') ≤ 5 * j := Nat.mul_le_mul_left 5 (Nat.sub_le j j')
      omega)
    rwa [show a + 5 * j - 5 * (j - j') = a + 5 * j' by
      rw [Nat.mul_sub]; have : 5 * j' ≤ 5 * j := Nat.mul_le_mul_left 5 hj'; omega] at this
  rw [← memJ, downclosed_eq_range J hdown, mem_range, hcard]

lemma flush_mem_iff' {B : Finset ℕ} (hB : Flush 5 B) (b : ℕ) : b ∈ B ↔ b / 5 < runner B (b % 5) := by
  rw [← flush_mem_iff hB (Nat.mod_lt b (by norm_num)), Nat.mod_add_div]

lemma filter_eq_image {B : Finset ℕ} (hB : Flush 5 B) {a : ℕ} (ha : a < 5) :
    B.filter (fun b => b % 5 = a) = (range (runner B a)).image (fun j => a + 5 * j) := by
  ext b
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hb, hba⟩
    refine ⟨b / 5, mem_range.2 ?_, by omega⟩
    rw [← flush_mem_iff hB ha]; rwa [show a + 5 * (b / 5) = b by omega]
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(flush_mem_iff hB ha j).2 (mem_range.1 hj), by omega⟩

lemma card_eq_runners (B : Finset ℕ) : B.card = ∑ a ∈ range 5, runner B a := by
  unfold runner
  exact card_eq_sum_card_fiberwise (fun b _ => mem_coe.2 (mem_range.2 (Nat.mod_lt b (by norm_num))))

lemma sum_runner_line (a k : ℕ) :
    2 * ∑ b ∈ (range k).image (fun j => a + 5 * j), b + 5 * k = 2 * a * k + 5 * (k * k) := by
  rw [sum_image (fun x _ y _ h => by have h' : a + 5 * x = a + 5 * y := h; omega), sum_add_distrib, sum_const, card_range,
    ← mul_sum, smul_eq_mul]
  have := sum_range_id_mul_two k
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel] at this
    nlinarith [this]

lemma sum_flush {B : Finset ℕ} (hB : Flush 5 B) :
    2 * ∑ b ∈ B, b + 5 * B.card = ∑ a ∈ range 5, (2 * a * runner B a + 5 * (runner B a * runner B a)) := by
  rw [card_eq_runners B, ← sum_fiberwise_of_maps_to (g := fun b => b % 5) (t := range 5)
    (fun b _ => mem_coe.2 (mem_range.2 (Nat.mod_lt b (by norm_num)))), mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun a ha => ?_)
  rw [mem_range] at ha
  rw [filter_eq_image hB ha, ← sum_runner_line, runner, filter_eq_image hB ha,
    card_image_of_injective _ (fun x y h => by have h' : a + 5 * x = a + 5 * y := h; omega), card_range]

lemma sum_id_int (n : ℕ) : ((∑ i ∈ range n, i : ℕ) : ℤ) * 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; push_cast at ih ⊢; linear_combination ih

/-! ## Charges -/

/-- Charge `n_a = #(beads on runner a) − m` of `μ` with `5m` beads. -/
def charge (μ : YoungDiagram) (m a : ℕ) : ℤ := (runner (betaSet μ (5 * m)) a : ℤ) - m

/-- The charge vector of the article, read with `5 ℓ(μ)` beads (`Phi_charge`: any `5m ≥ ℓ` gives the same). -/
def Phi (μ : YoungDiagram) : Pi.C4 :=
  ⟨charge μ (μ.colLen 0) 1, charge μ (μ.colLen 0) 2, charge μ (μ.colLen 0) 3, charge μ (μ.colLen 0) 4⟩

lemma betaSet_add5 (hr : μ.colLen 0 ≤ r) :
    betaSet μ (r + 5) = range 5 ∪ (betaSet μ r).image (· + 5) := by
  ext x
  rw [mem_union, mem_image, mem_range, mem_betaSet]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < r
    · right; exact ⟨beta μ r i, mem_betaSet.2 ⟨i, h, rfl⟩, by unfold beta; omega⟩
    · left; have := rowLen_eq_zero (μ := μ) (i := i) (by omega); unfold beta; omega
  · rintro (h | ⟨b, hb, rfl⟩)
    · refine ⟨r + 4 - x, by omega, ?_⟩
      have := rowLen_eq_zero (μ := μ) (i := r + 4 - x) (by omega); unfold beta; omega
    · obtain ⟨i, hi, rfl⟩ := mem_betaSet.1 hb
      exact ⟨i, by omega, by unfold beta; omega⟩

lemma runner_add5 (B : Finset ℕ) {a : ℕ} (ha : a < 5) :
    runner (range 5 ∪ B.image (· + 5)) a = runner B a + 1 := by
  unfold runner
  rw [filter_union, card_union_of_disjoint, filter_image, card_image_of_injective _ (add_left_injective 5)]
  · have : (range 5).filter (fun b => b % 5 = a) = {a} := by
      ext b; simp only [mem_filter, mem_range, mem_singleton]; omega
    rw [this, card_singleton, add_comm]
    congr 2
    exact filter_congr (fun b _ => by simp [Nat.add_mod_right])
  · rw [disjoint_left]
    intro b hb hb'
    simp only [mem_filter, mem_range, mem_image] at hb hb'
    omega

lemma charge_succ {m a : ℕ} (hr : μ.colLen 0 ≤ 5 * m) (ha : a < 5) :
    charge μ (m + 1) a = charge μ m a := by
  unfold charge
  rw [show 5 * (m + 1) = 5 * m + 5 by ring, betaSet_add5 hr, runner_add5 _ ha]
  push_cast; ring

lemma charge_le {m m' a : ℕ} (hr : μ.colLen 0 ≤ 5 * m) (hm : m ≤ m') (ha : a < 5) :
    charge μ m' a = charge μ m a := by
  induction m', hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [charge_succ (by omega) ha, ih]

lemma charge_indep {m m' a : ℕ} (hr : μ.colLen 0 ≤ 5 * m) (hr' : μ.colLen 0 ≤ 5 * m') (ha : a < 5) :
    charge μ m a = charge μ m' a := by
  rw [← charge_le hr (le_max_left m m') ha, ← charge_le hr' (le_max_right m m') ha]

/-- The charges of `Phi` are those read with any number `5m ≥ ℓ(μ)` of beads. -/
theorem Phi_charge {m : ℕ} (hr : μ.colLen 0 ≤ 5 * m) :
    Phi μ = ⟨charge μ m 1, charge μ m 2, charge μ m 3, charge μ m 4⟩ := by
  have h0 : μ.colLen 0 ≤ 5 * μ.colLen 0 := by omega
  simp only [Phi, charge_indep h0 hr (by norm_num : 1 < 5), charge_indep h0 hr (by norm_num : 2 < 5),
    charge_indep h0 hr (by norm_num : 3 < 5), charge_indep h0 hr (by norm_num : 4 < 5)]

lemma sum_charge (m : ℕ) :
    charge μ m 0 + charge μ m 1 + charge μ m 2 + charge μ m 3 + charge μ m 4 = 0 := by
  have h := card_eq_runners (betaSet μ (5 * m))
  rw [card_betaSet] at h
  simp only [sum_range_succ, sum_range_zero] at h
  unfold charge
  have h' : ((5 * m : ℕ) : ℤ) = _ := congrArg (Nat.cast (R := ℤ)) h
  push_cast at h'
  linarith

/-- GKS (2.3): `2|κ| = 5 Σ nᵢ² + 2 Σ i nᵢ` for a 5-core. -/
theorem size2_Phi (h : IsCore 5 μ) : Pi.size2 (Phi μ) = 2 * (μ.card : ℤ) := by
  obtain ⟨m, hm⟩ : ∃ m, m = μ.colLen 0 := ⟨_, rfl⟩
  have hr : μ.colLen 0 ≤ 5 * m := by omega
  have hB : Flush 5 (betaSet μ (5 * m)) := (isCore_iff_flush hr (by norm_num)).1 h
  have hs := sum_flush hB
  rw [sum_betaSet hr, card_betaSet] at hs
  have hz := sum_id_int (5 * m)
  have hc := card_eq_runners (betaSet μ (5 * m))
  rw [card_betaSet] at hc
  simp only [sum_range_succ, sum_range_zero] at hs hc
  have hs' := congrArg (Nat.cast (R := ℤ)) hs
  have hc' := congrArg (Nat.cast (R := ℤ)) hc
  push_cast at hs' hc' hz
  simp only [Phi, charge, Pi.size2]
  rw [← hm]
  generalize ((runner (betaSet μ (5 * m)) 0 : ℕ) : ℤ) = k0 at *
  generalize ((runner (betaSet μ (5 * m)) 1 : ℕ) : ℤ) = k1 at *
  generalize ((runner (betaSet μ (5 * m)) 2 : ℕ) : ℤ) = k2 at *
  generalize ((runner (betaSet μ (5 * m)) 3 : ℕ) : ℤ) = k3 at *
  generalize ((runner (betaSet μ (5 * m)) 4 : ℕ) : ℤ) = k4 at *
  generalize (∑ x ∈ range (5 * m), (x : ℤ)) = S at *
  have hk0 : k0 = 5 * m - k1 - k2 - k3 - k4 := by linarith
  subst hk0
  linear_combination hz - hs'

/-! ## The bijection -/

lemma card_filter_betaSet (x : ℕ) :
    ((betaSet μ r).filter (fun b => x ≤ b)).card = ((range r).filter (fun k => x ≤ beta μ r k)).card := by
  rw [betaSet, filter_image, card_image_of_injOn (beta_injOn.mono (coe_subset.2 (filter_subset _ _)))]

lemma mem_iff_count (hr : μ.colLen 0 ≤ r) {i j : ℕ} :
    (i, j) ∈ μ ↔ i < r ∧ i + 1 ≤ ((betaSet μ r).filter (fun b => r + j - i ≤ b)).card := by
  rw [card_filter_betaSet]
  constructor
  · intro h
    have hir : i < r := (mem_iff_lt_colLen.1 h).trans_le (colLen_le hr j)
    have hj := mem_iff_lt_rowLen.1 h
    refine ⟨hir, ?_⟩
    have hsub : range (i + 1) ⊆ (range r).filter (fun k => r + j - i ≤ beta μ r k) := by
      intro k hk
      rw [mem_range] at hk
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      have := beta_anti (μ := μ) (show k ≤ i by omega) hir
      unfold beta at this ⊢; omega
    simpa using card_le_card hsub
  · rintro ⟨hir, hc⟩
    by_contra hn
    have hj : ¬ j < μ.rowLen i := fun h' => hn (mem_iff_lt_rowLen.2 h')
    have hsub : (range r).filter (fun k => r + j - i ≤ beta μ r k) ⊆ range i := by
      intro k hk
      rw [mem_filter, mem_range] at hk
      rw [mem_range]
      by_contra hki
      have := beta_anti (μ := μ) (show i ≤ k by omega) hk.1
      have h2 := hk.2
      unfold beta at this h2; omega
    have := card_le_card hsub
    rw [card_range] at this; omega

lemma eq_of_betaSet {ν : YoungDiagram} (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r)
    (h : betaSet μ r = betaSet ν r) : μ = ν := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [mem_iff_count hμ, mem_iff_count hν, h]

theorem Phi_injective {ν : YoungDiagram} (hμ : IsCore 5 μ) (hν : IsCore 5 ν) (h : Phi μ = Phi ν) :
    μ = ν := by
  obtain ⟨M, hM⟩ : ∃ M, M = max (μ.colLen 0) (ν.colLen 0) := ⟨_, rfl⟩
  have h1 : μ.colLen 0 ≤ 5 * M := by omega
  have h2 : ν.colLen 0 ≤ 5 * M := by omega
  rw [Phi_charge h1, Phi_charge h2] at h
  simp only [Pi.C4.mk.injEq] at h
  obtain ⟨e1, e2, e3, e4⟩ := h
  have s1 := sum_charge (μ := μ) M
  have s2 := sum_charge (μ := ν) M
  have e0 : charge μ M 0 = charge ν M 0 := by linarith
  have hrun : ∀ a < 5, runner (betaSet μ (5 * M)) a = runner (betaSet ν (5 * M)) a := by
    intro a ha
    unfold charge at e0 e1 e2 e3 e4
    interval_cases a <;> omega
  apply eq_of_betaSet h1 h2
  have fμ := (isCore_iff_flush h1 (by norm_num)).1 hμ
  have fν := (isCore_iff_flush h2 (by norm_num)).1 hν
  ext b
  rw [flush_mem_iff' fμ, flush_mem_iff' fν, hrun _ (Nat.mod_lt _ (by norm_num))]

/-- Every finite set of `r` naturals is the β-set with `r` beads of a partition with at most `r` parts. -/
lemma exists_of_finset (B : Finset ℕ) {r : ℕ} (hr : B.card = r) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ r ∧ betaSet μ r = B := by
  let e := B.orderEmbOfFin hr
  let E : ℕ → ℕ := fun p => if h : p < r then e ⟨p, h⟩ else 0
  have Emono : ∀ p q, p < q → q < r → E p < E q := by
    intro p q hpq hq
    simp only [E, dite_eq_left hq, dite_eq_left (hpq.trans hq)]
    exact e.strictMono (Fin.mk_lt_mk.2 hpq)
  have gap : ∀ n p, p + n < r → n + E p ≤ E (p + n) := by
    intro n
    induction n with
    | zero => intro p _; simp
    | succ n ih =>
      intro p hp
      have h1 := ih p (by omega)
      have h2 := Emono (p + n) (p + n + 1) (by omega) hp
      rw [← add_assoc]; omega
  have Ege : ∀ p < r, p ≤ E p := fun p hp => by
    have := gap p 0 (by omega); rw [zero_add] at this; omega
  let f : ℕ → ℕ := fun i => if i < r then E (r - 1 - i) - (r - 1 - i) else 0
  have fanti : ∀ i i', i ≤ i' → f i' ≤ f i := by
    intro i i' hii'
    simp only [f]
    split_ifs with h1 h2
    · have := gap (i' - i) (r - 1 - i') (by omega)
      rw [show r - 1 - i' + (i' - i) = r - 1 - i by omega] at this
      omega
    · omega
    · omega
    · omega
  have f0 : ∀ i, f i ≤ f 0 := fun i => fanti 0 i (Nat.zero_le i)
  have fzero : ∀ i, r ≤ i → f i = 0 := fun i hi => by simp only [f]; rw [ite_eq_right (by omega)]
  have hlow : IsLowerSet ((((range r ×ˢ range (f 0 + 1)).filter (fun c : ℕ × ℕ => c.2 < f c.1)) :
      Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro a b hba ha
    rw [mem_coe, mem_filter, mem_product, mem_range, mem_range] at ha ⊢
    rw [Prod.le_def] at hba
    have := fanti b.1 a.1 hba.1
    have := f0 b.1
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  let μ : YoungDiagram := ⟨_, hlow⟩
  have hmem : ∀ i j, (i, j) ∈ μ ↔ j < f i := by
    intro i j
    rw [YoungDiagram.mem_mk, mem_filter, mem_product, mem_range, mem_range]
    have := f0 i
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨?_, by omega⟩, h⟩
      by_contra hi
      rw [fzero i (by omega)] at h; omega
  have hrow : ∀ i, μ.rowLen i = f i := fun i =>
    eq_of_forall_lt_iff (fun j => by rw [← mem_iff_lt_rowLen, hmem])
  have hcol : μ.colLen 0 ≤ r := by
    by_contra hc
    rw [not_le] at hc
    have := (hmem r 0).1 (mem_iff_lt_colLen.2 hc)
    rw [fzero r le_rfl] at this; omega
  refine ⟨μ, hcol, ?_⟩
  ext x
  rw [mem_betaSet]
  constructor
  · rintro ⟨i, hi, rfl⟩
    unfold beta
    rw [hrow]
    simp only [f, ite_eq_left hi]
    rw [Nat.sub_add_cancel (Ege _ (by omega))]
    simp only [E, dite_eq_left (show r - 1 - i < r by omega)]
    exact orderEmbOfFin_mem B hr _
  · intro hx
    have : x ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hx
    obtain ⟨⟨p, hp⟩, rfl⟩ := this
    refine ⟨r - 1 - p, by omega, ?_⟩
    unfold beta
    rw [hrow]
    simp only [f, ite_eq_left (show r - 1 - p < r by omega)]
    rw [show r - 1 - (r - 1 - p) = p by omega, Nat.sub_add_cancel (Ege p hp)]
    simp only [E, dite_eq_left hp]

theorem Phi_surjective (c : Pi.C4) : ∃ μ, IsCore 5 μ ∧ Phi μ = c := by
  obtain ⟨c1, c2, c3, c4⟩ := c
  let cv : ℕ → ℤ := fun a =>
    if a = 1 then c1 else if a = 2 then c2 else if a = 3 then c3 else if a = 4 then c4 else -(c1 + c2 + c3 + c4)
  let m : ℕ := (c1 + c2 + c3 + c4).natAbs + c1.natAbs + c2.natAbs + c3.natAbs + c4.natAbs
  let k : ℕ → ℕ := fun a => ((m : ℤ) + cv a).toNat
  have hk : ∀ a, (k a : ℤ) = m + cv a := by
    intro a
    simp only [k, cv, m]
    split_ifs <;> omega
  have hsum : k 0 + k 1 + k 2 + k 3 + k 4 = 5 * m := by
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3; have h4 := hk 4
    simp only [cv] at h0 h1 h2 h3 h4
    norm_num at h0 h1 h2 h3 h4
    omega
  let B : Finset ℕ := (range (5 * (k 0 + k 1 + k 2 + k 3 + k 4 + 1))).filter (fun b => b / 5 < k (b % 5))
  have memB : ∀ b, b ∈ B ↔ b / 5 < k (b % 5) := by
    intro b
    rw [mem_filter, mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have hb : k (b % 5) ≤ k 0 + k 1 + k 2 + k 3 + k 4 := by
        obtain h' | h' | h' | h' | h' : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
        all_goals rw [h']; omega
      omega
  have flB : Flush 5 B := by
    intro b hb h5
    rw [memB] at hb ⊢
    rw [show (b - 5) % 5 = b % 5 by omega]
    omega
  have runB : ∀ a < 5, runner B a = k a := by
    intro a ha
    unfold runner
    have hset : B.filter (fun b => b % 5 = a) = (range (k a)).image (fun j => a + 5 * j) := by
      ext b
      rw [mem_filter, memB, mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨b / 5, mem_range.2 (by rw [← h2]; exact h1), by omega⟩
      · rintro ⟨j, hj, rfl⟩
        rw [mem_range] at hj
        refine ⟨?_, by omega⟩
        rwa [show (a + 5 * j) % 5 = a by omega, show (a + 5 * j) / 5 = j by omega]
    rw [hset, card_image_of_injective _ (fun x y h => by have h' : a + 5 * x = a + 5 * y := h; omega),
      card_range]
  have cardB : B.card = 5 * m := by
    rw [card_eq_runners]
    simp only [sum_range_succ, sum_range_zero]
    rw [runB 0 (by norm_num), runB 1 (by norm_num), runB 2 (by norm_num), runB 3 (by norm_num),
      runB 4 (by norm_num)]
    omega
  obtain ⟨μ, hcol, hβ⟩ := exists_of_finset B cardB
  refine ⟨μ, (isCore_iff_flush hcol (by norm_num)).2 (hβ ▸ flB), ?_⟩
  rw [Phi_charge hcol]
  simp only [charge, hβ, runB 1 (by norm_num), runB 2 (by norm_num), runB 3 (by norm_num),
    runB 4 (by norm_num), hk, Pi.C4.mk.injEq]
  simp [cv]

/-- **GKS 1990, Bijection 2.** The charge vector is a bijection from the 5-cores onto `C4`
(the vectors `c ∈ ℤ⁵` with `Σ cᵢ = 0`), with `size2 c = 2|κ|`. -/
theorem Phi_bijective : Function.Bijective (fun μ : {μ : YoungDiagram // IsCore 5 μ} => Phi μ.1) :=
  ⟨fun μ ν h => Subtype.ext (Phi_injective μ.2 ν.2 h),
    fun c => (Phi_surjective c).elim fun μ h => ⟨⟨μ, h.1⟩, h.2⟩⟩

noncomputable def coreEquiv : {μ : YoungDiagram // IsCore 5 μ} ≃ Pi.C4 := Equiv.ofBijective _ Phi_bijective

theorem coreEquiv_size2 (μ : {μ : YoungDiagram // IsCore 5 μ}) :
    Pi.size2 (coreEquiv μ) = 2 * (μ.1.card : ℤ) := size2_Phi μ.2

/-- The 5-cores of size `n` are in bijection with the vectors `c` of `C4` with `size2 c = 2n`. -/
noncomputable def coresOfSize (n : ℕ) :
    {μ : YoungDiagram // IsCore 5 μ ∧ μ.card = n} ≃ {c : Pi.C4 // Pi.size2 c = 2 * n} where
  toFun μ := ⟨Phi μ.1, by rw [size2_Phi μ.2.1, μ.2.2]⟩
  invFun c := ⟨(coreEquiv.symm c.1).1, (coreEquiv.symm c.1).2, by
    have h := coreEquiv_size2 (coreEquiv.symm c.1)
    rw [Equiv.apply_symm_apply, c.2] at h
    omega⟩
  left_inv μ := by
    apply Subtype.ext
    have : coreEquiv ⟨μ.1, μ.2.1⟩ = Phi μ.1 := rfl
    simp only [← this, Equiv.symm_apply_apply]
  right_inv c := by
    apply Subtype.ext
    exact coreEquiv.apply_symm_apply c.1

/-! ## The sums over `coreSet` are sums over 5-cores -/

instance : DecidableEq YoungDiagram := fun a b => decidable_of_iff (a.cells = b.cells) YoungDiagram.ext_iff.symm

/-- The 5-cores `κ` with `8(|κ| + 1) = N` and `lin (Φ κ) ≡ r (mod 5)`. -/
noncomputable def coresN (N r : ℤ) : Finset YoungDiagram :=
  (Pi.coreSet N r).image (fun c => (coreEquiv.symm c).1)

lemma Phi_symm (c : Pi.C4) : Phi (coreEquiv.symm c).1 = c := coreEquiv.apply_symm_apply c

theorem mem_coresN {N r : ℤ} {κ : YoungDiagram} :
    κ ∈ coresN N r ↔ IsCore 5 κ ∧ 8 * ((κ.card : ℤ) + 1) = N ∧ (Pi.lin (Phi κ) - r) % 5 = 0 := by
  rw [coresN, mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [Pi.mem_coreSet] at hc
    have hs := coreEquiv_size2 (coreEquiv.symm c)
    rw [Equiv.apply_symm_apply] at hs
    refine ⟨(coreEquiv.symm c).2, by linarith [hc.1], by rw [Phi_symm]; exact hc.2⟩
  · rintro ⟨hκ, hN, hr⟩
    refine ⟨Phi κ, Pi.mem_coreSet.2 ⟨by rw [size2_Phi hκ]; linarith, hr⟩, ?_⟩
    have : coreEquiv.symm (Phi κ) = ⟨κ, hκ⟩ := coreEquiv.symm_apply_eq.2 rfl
    rw [this]

/-- Every sum over the vectors of `coreSet N r` is the sum over the 5-cores of `coresN N r`. -/
theorem sum_coreSet_eq {R : Type*} [AddCommMonoid R] (N r : ℤ) (g : Pi.C4 → R) :
    ∑ c ∈ Pi.coreSet N r, g c = ∑ κ ∈ coresN N r, g (Phi κ) := by
  rw [coresN, sum_image (fun c _ c' _ h => by
    have := congrArg Phi h
    rwa [Phi_symm, Phi_symm] at this)]
  exact sum_congr rfl (fun c _ => by rw [Phi_symm])

end Abacus
