import Mathlib
import Pi.Littlewood
import Pi.Theta5
/-! # Garvan's first coordinate is the GKS crank of the 5-core

`r_k(μ)` is the number of cells `(i, j)` of `μ` with content `j − i ≡ k (mod 5)` (Garvan 2001, cells labelled
`j − i mod t`). With `5m ≥ ℓ(μ)` beads and charges `n_a = #(beads on runner a) − m`:
* `five_contentCount`: `5 r_k = |μ| + Σ_a (5[(k+4) mod 5 < a] − a) n_a`, i.e. `5 r_k = |μ| − Σ a n_a + 5 Σ_{a > k−1} n_a`,
  the formula `5 r_k = |λ| + Σ_q ε(q − k) n_q` of Proposition `prop:Sigma`, Step 1 (`Σ n_a = 0`);
* `contentCount_core`: `r_k(μ) = r_k(core μ) + Σ_a |μ_a|` (the content vector moves by the 5-weight);
* `garvanC1_eq`: `2r₁ − r₂ + r₃ − 2r₄ = 2n₁ + n₂ + 2n₃ = −n₀ + n₁ + n₃ − n₄`, and `garvanC1_crank`: it is `≡ crankC (Φ μ)`
  (mod 5), the crank of the 5-core of `μ` (Proposition `prop:AB`, Step 3: `c₁ = crank κ`). -/
namespace Abacus

open Finset YoungDiagram

variable {μ : YoungDiagram}

/-- `r_k(μ)`: cells of content `≡ k (mod 5)`. -/
def contentCount (μ : YoungDiagram) (k : ℕ) : ℕ :=
  (μ.cells.filter (fun c => ((c.2 : ℤ) - c.1) % 5 = (k : ℤ))).card

/-- The periodic correction `5[k' < y mod 5] − (y mod 5)`. -/
def hcor (k' y : ℕ) : ℤ := 5 * (if k' < y % 5 then 1 else 0) - ((y % 5 : ℕ) : ℤ)

lemma count_shift (k' s L : ℕ) (hk : k' < 5) :
    5 * (((range L).filter (fun j => (j + s) % 5 = k')).card : ℤ) = L + hcor k' (L + s) - hcor k' s := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [range_add_one, filter_insert]
    have hnot : L ∉ (range L).filter (fun j => (j + s) % 5 = k') := by simp
    unfold hcor at ih ⊢
    split_ifs at ih ⊢ with h1 h2 h3 <;>
      first
      | (rw [card_insert_of_notMem hnot]; push_cast; omega)
      | (push_cast; omega)

lemma count_range5 (k' m : ℕ) (hk : k' < 5) :
    ((range (5 * m)).filter (fun j => j % 5 = k')).card = m := by
  have h := count_shift k' 0 (5 * m) hk
  simp only [add_zero] at h
  unfold hcor at h
  have : (5 * m) % 5 = 0 := by omega
  rw [this] at h
  simp only [Nat.zero_mod, Nat.not_lt_zero, ite_false] at h
  push_cast at h
  omega

lemma sum_hcor_eq (B : Finset ℕ) (k' : ℕ) :
    ∑ b ∈ B, hcor k' b = ∑ a ∈ range 5, (runner B a : ℤ) * hcor k' a := by
  rw [← sum_fiberwise_of_maps_to (g := fun b => b % 5) (t := range 5)
    (fun b _ => mem_coe.2 (mem_range.2 (Nat.mod_lt b (by norm_num))))]
  refine sum_congr rfl (fun a ha => ?_)
  rw [mem_range] at ha
  have : ∀ b ∈ B.filter (fun b => b % 5 = a), hcor k' b = hcor k' a := by
    intro b hb
    rw [mem_filter] at hb
    unfold hcor
    rw [hb.2, Nat.mod_eq_of_lt ha]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, runner]

lemma contentCount_rows {m : ℕ} (hr : μ.colLen 0 ≤ 5 * m) (k : ℕ) (hk : k < 5) :
    contentCount μ k = ∑ i ∈ range (5 * m),
      ((range (μ.rowLen i)).filter (fun j => (j + (5 * m - 1 - i)) % 5 = (k + 4) % 5)).card := by
  have hf : ∀ c ∈ μ.cells.filter (fun c => ((c.2 : ℤ) - c.1) % 5 = (k : ℤ)), c.1 ∈ range (5 * m) := by
    intro c hc
    rw [mem_filter, mem_cells] at hc
    rw [mem_range]
    have h1 : c.1 < μ.colLen c.2 := mem_iff_lt_colLen.1 (by simpa using hc.1)
    have h2 := μ.colLen_anti 0 c.2 (Nat.zero_le _)
    omega
  rw [contentCount, card_eq_sum_card_fiberwise hf]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  refine card_bij' (fun c _ => c.2) (fun j _ => (i, j)) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter, mem_cells] at hc
    obtain ⟨⟨hc, hk'⟩, rfl⟩ := hc
    have hc' : (c.1, c.2) ∈ μ := hc
    simp only [mem_filter, mem_range]
    refine ⟨mem_iff_lt_rowLen.1 hc', ?_⟩
    omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    simp only [mem_filter, mem_cells, and_true]
    refine ⟨mem_iff_lt_rowLen.2 hj.1, ?_⟩
    omega
  · intro c hc
    simp only [mem_filter] at hc
    obtain ⟨_, rfl⟩ := hc
    rfl
  · intro j _
    rfl

/-- `5 r_k = |μ| + Σ_a (5[(k+4) mod 5 < a] − a) n_a` with `5m ≥ ℓ(μ)` beads. -/
theorem five_contentCount {m : ℕ} (hr : μ.colLen 0 ≤ 5 * m) (k : ℕ) (hk : k < 5) :
    5 * (contentCount μ k : ℤ) = μ.card + ∑ a ∈ range 5, charge μ m a * hcor ((k + 4) % 5) a := by
  have hk' : (k + 4) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [contentCount_rows hr k hk]
  push_cast
  rw [mul_sum]
  have hrow : ∀ i ∈ range (5 * m),
      5 * (((range (μ.rowLen i)).filter (fun j => (j + (5 * m - 1 - i)) % 5 = (k + 4) % 5)).card : ℤ) =
        μ.rowLen i + hcor ((k + 4) % 5) (beta μ (5 * m) i) - hcor ((k + 4) % 5) (5 * m - 1 - i) := by
    intro i _
    rw [count_shift _ _ _ hk']
    rfl
  rw [sum_congr rfl hrow, sum_sub_distrib, sum_add_distrib]
  have hcard : (μ.card : ℤ) = ∑ i ∈ range (5 * m), (μ.rowLen i : ℤ) := by
    rw [card_eq_sum hr]; push_cast; rfl
  have hbeta : ∑ i ∈ range (5 * m), hcor ((k + 4) % 5) (beta μ (5 * m) i) =
      ∑ a ∈ range 5, (runner (betaSet μ (5 * m)) a : ℤ) * hcor ((k + 4) % 5) a := by
    rw [← sum_hcor_eq, betaSet, sum_image beta_injOn]
  have hempty : ∑ i ∈ range (5 * m), hcor ((k + 4) % 5) (5 * m - 1 - i) =
      ∑ a ∈ range 5, (m : ℤ) * hcor ((k + 4) % 5) a := by
    rw [sum_range_reflect (fun i => hcor ((k + 4) % 5) i) (5 * m), sum_hcor_eq]
    refine sum_congr rfl (fun a ha => ?_)
    rw [mem_range] at ha
    rw [runner, count_range5 a m ha]
  rw [hcard, hbeta, hempty, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl (fun a _ => ?_)
  unfold charge
  ring

/-- The same, in the charges of `Φ μ` (`n₀ = −(n₁ + n₂ + n₃ + n₄)`): `5 r_k = |μ| − Σ a n_a + 5 Σ_{a > (k+4) mod 5} n_a`. -/
theorem five_contentCount_Phi (μ : YoungDiagram) (k : ℕ) (hk : k < 5) :
    5 * (contentCount μ k : ℤ) = μ.card - Pi.lin (Phi μ) +
      5 * ((if (k + 4) % 5 < 1 then (Phi μ).c1 else 0) + (if (k + 4) % 5 < 2 then (Phi μ).c2 else 0) +
        (if (k + 4) % 5 < 3 then (Phi μ).c3 else 0) + (if (k + 4) % 5 < 4 then (Phi μ).c4 else 0)) := by
  have hr : μ.colLen 0 ≤ 5 * μ.colLen 0 := by omega
  rw [five_contentCount hr k hk]
  have h0 := sum_charge (μ := μ) (μ.colLen 0)
  simp only [Phi, Pi.lin, sum_range_succ, sum_range_zero, hcor]
  have hk4 : (k + 4) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases h : (k + 4) % 5 <;> simp <;> linarith

/-- The content vector moves by the 5-weight: `r_k(μ) = r_k(core μ) + Σ_a |μ_a|`. -/
theorem contentCount_core (μ : YoungDiagram) (k : ℕ) (hk : k < 5) :
    contentCount μ k = contentCount (core μ) k + ∑ a : Fin 5, (quot μ a).card := by
  have h1 := five_contentCount_Phi μ k hk
  have h2 := five_contentCount_Phi (core μ) k hk
  rw [Phi_core] at h2
  have h3 := card_eq_core_add_quot μ
  have h3' : (μ.card : ℤ) = (core μ).card + 5 * ((∑ a : Fin 5, (quot μ a).card : ℕ) : ℤ) := by
    rw [h3]; push_cast; ring
  have : (contentCount μ k : ℤ) = contentCount (core μ) k + ((∑ a : Fin 5, (quot μ a).card : ℕ) : ℤ) := by
    linarith
  exact_mod_cast this

/-- Garvan's first coordinate `c₁ = 2r₁ − r₂ + r₃ − 2r₄`, exactly: `2n₁ + n₂ + 2n₃ = −n₀ + n₁ + n₃ − n₄`. -/
def garvanC1 (μ : YoungDiagram) : ℤ :=
  2 * contentCount μ 1 - contentCount μ 2 + contentCount μ 3 - 2 * contentCount μ 4

theorem garvanC1_eq (μ : YoungDiagram) :
    garvanC1 μ = 2 * (Phi μ).c1 + (Phi μ).c2 + 2 * (Phi μ).c3 := by
  have e1 := five_contentCount_Phi μ 1 (by norm_num)
  have e2 := five_contentCount_Phi μ 2 (by norm_num)
  have e3 := five_contentCount_Phi μ 3 (by norm_num)
  have e4 := five_contentCount_Phi μ 4 (by norm_num)
  norm_num at e1 e2 e3 e4
  unfold garvanC1
  linarith

/-- In the four charges `n₀ = −(n₁ + … + n₄)` this is `−n₀ + n₁ + n₃ − n₄` (article, `prop:AB` Step 3). -/
theorem garvanC1_eq' (μ : YoungDiagram) :
    garvanC1 μ = (Phi μ).c1 + (Phi μ).c2 + (Phi μ).c3 + (Phi μ).c4 + (Phi μ).c1 + (Phi μ).c3 - (Phi μ).c4 := by
  rw [garvanC1_eq]; ring

/-- `c₁ ≡ crank κ (mod 5)`: Garvan's first coordinate is the GKS crank of the 5-core of `μ`. -/
theorem garvanC1_crank (μ : YoungDiagram) : (garvanC1 μ - Pi.crankC (Phi (core μ))) % 5 = 0 := by
  rw [Phi_core, garvanC1_eq, Pi.crankC]
  omega

/-- `c₁(μ) = c₁(core μ)`. -/
theorem garvanC1_core (μ : YoungDiagram) : garvanC1 μ = garvanC1 (core μ) := by
  rw [garvanC1_eq, garvanC1_eq, Phi_core]

end Abacus
