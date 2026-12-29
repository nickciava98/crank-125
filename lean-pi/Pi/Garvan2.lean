import Mathlib
import Pi.Garvan1
/-! # Garvan's second coordinate: `s`, `r₂ − r₃` and `c₃` (Garvan 2001, Theorem 3.4)

With `r_k = contentCount μ k` and `n` the charges of `μ` (those of its 5-core):
* `contentCount_sub`: `r_i − r_{i+1} = n_i` (indices mod 5); in particular `r₂ − r₃ = n₂` depends only on the core;
* `garvanS_core`: `s = r₀ − Σ_i (r_i² − r_i r_{i+1}) = 0` on 5-cores, and `garvanS_eq`: `s(μ) = Σ_a |μ_a|`, the 5-weight;
* `garvanC3_mod`: Garvan's `c₃` of (3.7), with the last floor read as the level of the dummy bead `y_i ≡ i` in
  `[−ℓ−5, −ℓ−1]` (the reading of the article), satisfies `c₃ ≡ Σ_a a |μ_a| (mod 5)`: Garvan's Lemma 2.1 and `c₃(κ) = 0`
  (Proposition `prop:Sigma`, Steps 1–2) in one statement;
* `garvanCell_of_not_dvd`: if `5 ∤ w` the cell `(c₁, c₃)` of Garvan's Theorem 3.4 is `(crank κ, Σ_a a|μ_a|)`
  (Proposition `prop:AB`, Step 3), and `garvanCell_of_dvd`: if `5 ∣ w` it is `(c₁, r₂ − r₃) = (crank κ, n₂)`, a function
  of the 5-core only. -/
namespace Abacus

open Finset YoungDiagram

variable {μ : YoungDiagram}

/-! ## The differences `r_i − r_{i+1}` -/

theorem contentCount_sub (μ : YoungDiagram) :
    (contentCount μ 0 : ℤ) - contentCount μ 1 = -((Phi μ).c1 + (Phi μ).c2 + (Phi μ).c3 + (Phi μ).c4) ∧
    (contentCount μ 1 : ℤ) - contentCount μ 2 = (Phi μ).c1 ∧
    (contentCount μ 2 : ℤ) - contentCount μ 3 = (Phi μ).c2 ∧
    (contentCount μ 3 : ℤ) - contentCount μ 4 = (Phi μ).c3 ∧
    (contentCount μ 4 : ℤ) - contentCount μ 0 = (Phi μ).c4 := by
  have e0 := five_contentCount_Phi μ 0 (by norm_num)
  have e1 := five_contentCount_Phi μ 1 (by norm_num)
  have e2 := five_contentCount_Phi μ 2 (by norm_num)
  have e3 := five_contentCount_Phi μ 3 (by norm_num)
  have e4 := five_contentCount_Phi μ 4 (by norm_num)
  norm_num at e0 e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## Garvan's `s` -/

/-- `s = r₀ − Σ_i (r_i² − r_i r_{i+1})`. -/
def garvanS (μ : YoungDiagram) : ℤ :=
  (contentCount μ 0 : ℤ) -
    (((contentCount μ 0 : ℤ) ^ 2 - contentCount μ 0 * contentCount μ 1) +
     ((contentCount μ 1 : ℤ) ^ 2 - contentCount μ 1 * contentCount μ 2) +
     ((contentCount μ 2 : ℤ) ^ 2 - contentCount μ 2 * contentCount μ 3) +
     ((contentCount μ 3 : ℤ) ^ 2 - contentCount μ 3 * contentCount μ 4) +
     ((contentCount μ 4 : ℤ) ^ 2 - contentCount μ 4 * contentCount μ 0))

/-- `s = 0` exactly on 5-cores. -/
theorem garvanS_core (h : IsCore 5 μ) : garvanS μ = 0 := by
  have e0 := five_contentCount_Phi μ 0 (by norm_num)
  norm_num at e0
  have hs := size2_Phi h
  obtain ⟨d0, d1, d2, d3, d4⟩ := contentCount_sub μ
  set c := Phi μ
  have h2r : 2 * (contentCount μ 0 : ℤ) =
      (c.c1 + c.c2 + c.c3 + c.c4) ^ 2 + c.c1 ^ 2 + c.c2 ^ 2 + c.c3 ^ 2 + c.c4 ^ 2 := by
    unfold Pi.size2 at hs; unfold Pi.lin at e0; linarith
  have key : 2 * garvanS μ = 0 := by
    unfold garvanS
    linear_combination h2r
      - ((contentCount μ 0 : ℤ) - contentCount μ 1 - (c.c1 + c.c2 + c.c3 + c.c4)) * d0
      - ((contentCount μ 1 : ℤ) - contentCount μ 2 + c.c1) * d1
      - ((contentCount μ 2 : ℤ) - contentCount μ 3 + c.c2) * d2
      - ((contentCount μ 3 : ℤ) - contentCount μ 4 + c.c3) * d3
      - ((contentCount μ 4 : ℤ) - contentCount μ 0 + c.c4) * d4
  linarith

/-- `s(μ) = w`, the 5-weight `Σ_a |μ_a|`. -/
theorem garvanS_eq (μ : YoungDiagram) : garvanS μ = ∑ a : Fin 5, ((quot μ a).card : ℤ) := by
  have h := garvanS_core (isCore_core μ)
  have k0 := contentCount_core μ 0 (by norm_num)
  have k1 := contentCount_core μ 1 (by norm_num)
  have k2 := contentCount_core μ 2 (by norm_num)
  have k3 := contentCount_core μ 3 (by norm_num)
  have k4 := contentCount_core μ 4 (by norm_num)
  unfold garvanS at h ⊢
  rw [k0, k1, k2, k3, k4]
  push_cast at h ⊢
  linear_combination h

/-! ## Garvan's `c₃` -/

/-- `x_j = λ_{j+1} − (j + 1)` (0-indexed rows). -/
def xG (μ : YoungDiagram) (j : ℕ) : ℤ := (μ.rowLen j : ℤ) - j - 1

/-- `d_i`: number of rows `j < ℓ` with `x_j ≡ i (mod 5)`. -/
def dG (μ : YoungDiagram) (i : ℕ) : ℕ := ((range (μ.colLen 0)).filter (fun j => xG μ j % 5 = (i : ℤ))).card

/-- The dummy bead `y_i ≡ i (mod 5)` in `[−ℓ−5, −ℓ−1]`. -/
def yG (μ : YoungDiagram) (i : ℕ) : ℤ := -(μ.colLen 0 : ℤ) - 1 - ((-(μ.colLen 0 : ℤ) - 1 - i) % 5)

/-- Garvan (3.7): `c₃ = Σ_j x_j ⌊x_j/5⌋ − Σ_i i (d_i(d_i+1)/2 + d_i ⌊y_i/5⌋)`. -/
def garvanC3 (μ : YoungDiagram) : ℤ :=
  ∑ j ∈ range (μ.colLen 0), xG μ j * (xG μ j / 5) -
    ∑ i ∈ range 5, (i : ℤ) * (((dG μ i : ℤ) * (dG μ i + 1)) / 2 + dG μ i * (yG μ i / 5))

lemma two_card_ofBeta (J : Finset ℕ) :
    2 * ((ofBeta J).card : ℤ) = 2 * ∑ x ∈ J, (x : ℤ) - J.card * (J.card - 1) := by
  have h := sum_betaSet (ofBeta_colLen J)
  rw [betaSet_ofBeta] at h
  have h' : ((∑ x ∈ J, x : ℕ) : ℤ) = (ofBeta J).card + ((∑ i ∈ range J.card, i : ℕ) : ℤ) := by
    rw [h]; push_cast; ring
  have hid := sum_id_int J.card
  push_cast at h' hid ⊢
  linarith

lemma sum_quotSet (B : Finset ℕ) (a : ℕ) :
    ∑ x ∈ quotSet B a, (x : ℤ) = ∑ b ∈ B.filter (fun b => b % 5 = a), ((b / 5 : ℕ) : ℤ) := by
  rw [quotSet, sum_image]
  intro x hx y hy hxy
  simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
  have h' : x / 5 = y / 5 := hxy
  omega

/-- Sums over the beads of runner `a`, read row by row. -/
lemma sum_runner_rows (r a : ℕ) (g : ℕ → ℤ) :
    ∑ b ∈ (betaSet μ r).filter (fun b => b % 5 = a), g b =
      ∑ i ∈ range r, if beta μ r i % 5 = a then g (beta μ r i) else 0 := by
  rw [sum_filter, betaSet, sum_image beta_injOn]

lemma count_levels (a N : ℕ) (ha : a < 5) :
    2 * ∑ b ∈ range N, (if b % 5 = a then ((b / 5 : ℕ) : ℤ) else 0) =
      (((range N).filter (fun b => b % 5 = a)).card : ℤ) *
        (((range N).filter (fun b => b % 5 = a)).card - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hc := count_shift a 0 N ha
    simp only [add_zero] at hc
    unfold hcor at hc
    rw [sum_range_succ, range_add_one, filter_insert]
    have hnot : N ∉ (range N).filter (fun b => b % 5 = a) := by simp
    by_cases hN : N % 5 = a
    · rw [if_pos hN, if_pos hN, card_insert_of_notMem hnot]
      have hNe : N / 5 = ((range N).filter (fun b => b % 5 = a)).card := by
        split_ifs at hc <;> omega
      rw [hNe, mul_add, ih]
      push_cast
      ring
    · rw [if_neg hN, if_neg hN, add_zero, ih]

/-- `2|μ_a| = 2 Σ_{x_j ≡ a} ⌊x_j/5⌋ − 2 d_a ⌊y_a/5⌋ − d_a(d_a + 1)`. -/
theorem two_card_quot (μ : YoungDiagram) (a : ℕ) (ha : a < 5) :
    2 * ((quot μ ⟨a, ha⟩).card : ℤ) =
      2 * ∑ j ∈ range (μ.colLen 0), (if xG μ j % 5 = a then xG μ j / 5 else 0) -
        2 * dG μ a * (yG μ a / 5) - dG μ a * (dG μ a + 1) := by
  set ℓ := μ.colLen 0 with hℓ
  set m := ℓ + 1 with hm
  have hr : ℓ ≤ 5 * m := by omega
  rw [quot_eq hr, two_card_ofBeta, card_quotSet, sum_quotSet, runner, card_eq_sum_ones, sum_filter, sum_filter,
    betaSet, sum_image beta_injOn, sum_image beta_injOn, ← sum_range_add_sum_Ico _ hr, ← sum_range_add_sum_Ico _ hr]
  -- the rows `i < ℓ` are the actual beads `x_i + 5m`, the rows `ℓ ≤ i < 5m` the empty ones
  have hbig : ∀ i ∈ Ico ℓ (5 * m), beta μ (5 * m) i = 5 * m - 1 - i := by
    intro i hi
    rw [mem_Ico] at hi
    have := rowLen_eq_zero (μ := μ) (i := i) (by omega)
    unfold beta; omega
  have hsmall : ∀ i ∈ range ℓ, (beta μ (5 * m) i : ℤ) = xG μ i + 5 * m := by
    intro i hi
    rw [mem_range] at hi
    unfold beta xG
    have h1 : 5 * m - 1 - i + i + 1 = 5 * m := by omega
    have h2 : ((5 * m - 1 - i : ℕ) : ℤ) + i + 1 = 5 * m := by exact_mod_cast h1
    push_cast; linarith
  set N := 5 * m - ℓ with hN
  have E1 : ∑ i ∈ Ico ℓ (5 * m), (if beta μ (5 * m) i % 5 = a then ((beta μ (5 * m) i / 5 : ℕ) : ℤ) else 0) =
      ∑ b ∈ range N, (if b % 5 = a then ((b / 5 : ℕ) : ℤ) else 0) := by
    have h : ∀ i ∈ Ico ℓ (5 * m), (if beta μ (5 * m) i % 5 = a then ((beta μ (5 * m) i / 5 : ℕ) : ℤ) else 0) =
        (fun b => if b % 5 = a then ((b / 5 : ℕ) : ℤ) else 0) (5 * m - 1 - i) := by
      intro i hi; rw [hbig i hi]
    rw [sum_congr rfl h, sum_Ico_reflect (fun b => if b % 5 = a then ((b / 5 : ℕ) : ℤ) else 0) ℓ
      (by omega : 5 * m ≤ 5 * m - 1 + 1),
      show 5 * m - 1 + 1 - 5 * m = 0 by omega, show 5 * m - 1 + 1 - ℓ = N by omega, ← range_eq_Ico]
  have E2 : ∑ i ∈ Ico ℓ (5 * m), (if beta μ (5 * m) i % 5 = a then (1 : ℕ) else 0) =
      ∑ b ∈ range N, (if b % 5 = a then (1 : ℕ) else 0) := by
    have h : ∀ i ∈ Ico ℓ (5 * m), (if beta μ (5 * m) i % 5 = a then (1 : ℕ) else 0) =
        (fun b => if b % 5 = a then (1 : ℕ) else 0) (5 * m - 1 - i) := by
      intro i hi; rw [hbig i hi]
    rw [sum_congr rfl h, sum_Ico_reflect (fun b => if b % 5 = a then (1 : ℕ) else 0) ℓ
      (by omega : 5 * m ≤ 5 * m - 1 + 1),
      show 5 * m - 1 + 1 - 5 * m = 0 by omega, show 5 * m - 1 + 1 - ℓ = N by omega, ← range_eq_Ico]
  rw [E1, E2]
  -- empty beads
  set e := ((range N).filter (fun b => b % 5 = a)).card with he
  have hlev := count_levels a N ha
  have hcnt : ∑ b ∈ range N, (if b % 5 = a then (1 : ℕ) else 0) = e := by
    rw [← sum_filter, ← card_eq_sum_ones]
  have hce := count_shift a 0 N ha
  simp only [add_zero] at hce
  rw [← he] at hce
  unfold hcor at hce
  have hey : (e : ℤ) = yG μ a / 5 + m + 1 := by
    unfold yG
    rw [← hℓ]
    split_ifs at hce <;> push_cast at hce <;> omega
  -- actual beads
  have hd : ∑ i ∈ range ℓ, (if beta μ (5 * m) i % 5 = a then (1 : ℕ) else 0) = dG μ a := by
    rw [dG, ← hℓ, card_eq_sum_ones, sum_filter]
    refine sum_congr rfl (fun i hi => ?_)
    have h1 := hsmall i hi
    have : beta μ (5 * m) i % 5 = a ↔ xG μ i % 5 = (a : ℤ) := by omega
    simp only [this]
  have hx : ∑ i ∈ range ℓ, (if beta μ (5 * m) i % 5 = a then ((beta μ (5 * m) i / 5 : ℕ) : ℤ) else 0) =
      ∑ j ∈ range ℓ, (if xG μ j % 5 = a then xG μ j / 5 else 0) + dG μ a * m := by
    rw [← hd]
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    have h1 := hsmall i hi
    have : beta μ (5 * m) i % 5 = a ↔ xG μ i % 5 = (a : ℤ) := by omega
    by_cases hc : xG μ i % 5 = (a : ℤ)
    · rw [if_pos (this.2 hc), if_pos hc, if_pos (this.2 hc)]; omega
    · rw [if_neg (fun h => hc (this.1 h)), if_neg hc, if_neg (fun h => hc (this.1 h))]; simp
  rw [hx, hcnt, hd]
  push_cast at hlev ⊢
  rw [hey] at hlev ⊢
  nlinarith [hlev]

lemma xG_mul_mod (x : ℤ) : x * (x / 5) = (x % 5) * (x / 5) + 5 * (x / 5) ^ 2 := by
  have := Int.emod_add_mul_ediv x 5
  linear_combination (-(x / 5)) * this

/-- Garvan's Lemma 2.1 with `c₃(κ) = 0`: `c₃(μ) ≡ Σ_a a|μ_a| (mod 5)`. -/
theorem garvanC3_mod (μ : YoungDiagram) :
    (garvanC3 μ - ∑ a : Fin 5, (a : ℤ) * (quot μ a).card) % 5 = 0 := by
  have hq : ∀ a : Fin 5, 2 * ((quot μ a).card : ℤ) =
      2 * ∑ j ∈ range (μ.colLen 0), (if xG μ j % 5 = (a : ℕ) then xG μ j / 5 else 0) -
        2 * dG μ a * (yG μ a / 5) - dG μ a * (dG μ a + 1) := fun a => two_card_quot μ a a.isLt
  have hsplit : ∑ j ∈ range (μ.colLen 0), xG μ j * (xG μ j / 5) =
      ∑ i ∈ range 5, (i : ℤ) * ∑ j ∈ range (μ.colLen 0), (if xG μ j % 5 = (i : ℕ) then xG μ j / 5 else 0) +
        5 * ∑ j ∈ range (μ.colLen 0), (xG μ j / 5) ^ 2 := by
    rw [sum_congr rfl (fun j _ => xG_mul_mod (xG μ j)), sum_add_distrib, ← mul_sum]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => ?_)
    have h0 := Int.emod_nonneg (xG μ j) (by norm_num : (5 : ℤ) ≠ 0)
    have h5 := Int.emod_lt_of_pos (xG μ j) (by norm_num : (0 : ℤ) < 5)
    simp only [sum_range_succ, sum_range_zero, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
    generalize xG μ j % 5 = r at h0 h5 ⊢
    interval_cases r <;> simp
  have hdiv : ∀ i, ((dG μ i : ℤ) * (dG μ i + 1)) / 2 * 2 = (dG μ i : ℤ) * (dG μ i + 1) := fun i =>
    Int.ediv_mul_cancel (by
      rcases Int.even_mul_succ_self (dG μ i : ℤ) with ⟨k, hk⟩
      exact ⟨k, by rw [hk]; ring⟩)
  have key : 2 * (garvanC3 μ - ∑ a : Fin 5, (a : ℤ) * (quot μ a).card) =
      10 * ∑ j ∈ range (μ.colLen 0), (xG μ j / 5) ^ 2 := by
    unfold garvanC3
    rw [hsplit]
    simp only [Fin.sum_univ_five, sum_range_succ, sum_range_zero] at hq ⊢
    have q0 := hq 0; have q1 := hq 1; have q2 := hq 2; have q3 := hq 3; have q4 := hq 4
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at q0 q1 q2 q3 q4
    have h1 := hdiv 1; have h2 := hdiv 2; have h3 := hdiv 3; have h4 := hdiv 4
    push_cast at q0 q1 q2 q3 q4 h1 h2 h3 h4 ⊢
    norm_num at q3 q4 ⊢
    linear_combination (-1 : ℤ) * q1 - 2 * q2 - 3 * q3 - 4 * q4 - 1 * h1 - 2 * h2 - 3 * h3 - 4 * h4
  omega

/-! ## The cell of Garvan's Theorem 3.4 -/

/-- Garvan's crank modulo 25 (Theorem 3.4): `(c₁, r₂ − r₃)` if `s ≡ 0`, `(c₁, c₃)` otherwise, in `ZMod 5 × ZMod 5`. -/
def garvanCell (μ : YoungDiagram) : ZMod 5 × ZMod 5 :=
  if garvanS μ % 5 = 0 then ((garvanC1 μ : ZMod 5), ((((contentCount μ 2 : ℤ) - contentCount μ 3) : ℤ) : ZMod 5))
  else ((garvanC1 μ : ZMod 5), (garvanC3 μ : ZMod 5))

lemma zmod_eq_of_sub_emod {x y : ℤ} (h : (x - y) % 5 = 0) : (x : ZMod 5) = (y : ZMod 5) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  omega

/-- `5 ∤ w`: the cell is `(crank κ, Σ_a a|μ_a|)` (`prop:AB`, Step 3). -/
theorem garvanCell_of_not_dvd (h : ¬ (5 : ℤ) ∣ ∑ a : Fin 5, ((quot μ a).card : ℤ)) :
    garvanCell μ = ((Pi.crankC (Phi (core μ)) : ZMod 5), ((∑ a : Fin 5, (a : ℤ) * (quot μ a).card : ℤ) : ZMod 5)) := by
  have hs : ¬ garvanS μ % 5 = 0 := by rw [garvanS_eq]; omega
  rw [garvanCell, if_neg hs, zmod_eq_of_sub_emod (garvanC1_crank μ), zmod_eq_of_sub_emod (garvanC3_mod μ)]

/-- `5 ∣ w`: the cell is `(crank κ, n₂)`, a function of the 5-core of `μ` only. -/
theorem garvanCell_of_dvd (h : (5 : ℤ) ∣ ∑ a : Fin 5, ((quot μ a).card : ℤ)) :
    garvanCell μ = ((Pi.crankC (Phi (core μ)) : ZMod 5), ((Phi (core μ)).c2 : ZMod 5)) := by
  have hs : garvanS μ % 5 = 0 := by rw [garvanS_eq]; omega
  rw [garvanCell, if_pos hs, zmod_eq_of_sub_emod (garvanC1_crank μ), (contentCount_sub μ).2.2.1, Phi_core]

end Abacus
