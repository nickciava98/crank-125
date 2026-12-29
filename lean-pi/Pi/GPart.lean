import Pi.PartGF
/-! # Theorem G, part 2: `p(k)` for `k ≤ 24`

Mathlib's `Fintype (Nat.Partition k)` is too slow to evaluate at `k = 24`. The values come from `1/E = Σ p(k) xᵏ`
(`Pi.coeff_invE`): the coefficients of `E = Π(1 − xᵏ)` up to `x²⁴` are computed from the truncated product
(`coeff_E1s`), and `E · (1/E) = 1` determines `p(0), …, p(24)` one after the other (`card_partition`). -/
namespace GT

open Finset PowerSeries

/-- `p(0), …, p(24)`. -/
def pval : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575]

/-- Coefficients of `Π_{k < K} (1 − x^{k+1})` up to `x²⁴`. -/
def cfL : ℕ → List ℤ
  | 0 => (List.range 25).map (fun d => if d = 0 then 1 else 0)
  | K + 1 => (List.range 25).map (fun d => (cfL K).getD d 0 - if K + 1 ≤ d then (cfL K).getD (d - (K + 1)) 0 else 0)

lemma cfL_getD (K d : ℕ) (hd : d < 25) :
    (cfL (K + 1)).getD d 0 = (cfL K).getD d 0 - if K + 1 ≤ d then (cfL K).getD (d - (K + 1)) 0 else 0 := by
  rw [cfL, List.getD_eq_getElem _ _ (by simp; exact hd)]
  simp

lemma cfL0_getD (d : ℕ) (hd : d < 25) : (cfL 0).getD d 0 = if d = 0 then 1 else 0 := by
  rw [cfL, List.getD_eq_getElem _ _ (by simp; exact hd)]
  simp

lemma coeff_prodE (K d : ℕ) (hd : d < 25) :
    (∏ k ∈ range K, (1 - Polynomial.X ^ (k + 1) : Polynomial ℤ)).coeff d = (cfL K).getD d 0 := by
  induction K generalizing d with
  | zero => rw [prod_range_zero, cfL0_getD d hd, Polynomial.coeff_one]
  | succ K ih =>
    rw [prod_range_succ, mul_sub, mul_one, Polynomial.coeff_sub, cfL_getD K d hd, ih d hd,
      Polynomial.coeff_mul_X_pow']
    split_ifs with h
    · rw [ih (d - (K + 1)) (by omega)]
    · rfl

/-- `E` up to `x²⁴` (Euler's pentagonal numbers). -/
def eval : List ℤ := [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0]

lemma cfL25 : cfL 25 = eval := by decide

lemma coeff_E1s (d : ℕ) (hd : d < 25) : coeff d (Pi.E1s : PowerSeries ℤ) = eval.getD d 0 := by
  rw [Pi.E1s, Triple.coeff_lim Pi.stab_E1 (show d ≤ 25 by omega), coeff_prodE 25 d hd, cfL25]

lemma E_mul_invE : (Pi.E1s : PowerSeries ℤ) * (Pi.invE : PowerSeries ℤ) = 1 := by
  have h := mul_invOfUnit (PowerSeries.map (Int.castRingHom ℤ) (Pi.E1s : PowerSeries ℤ)) 1 (Pi.constantCoeff_E1s (R := ℤ))
  have e : PowerSeries.map (Int.castRingHom ℤ) (Pi.E1s : PowerSeries ℤ) = Pi.E1s := by
    rw [show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext_int _ _, PowerSeries.map_id (R := ℤ)]; rfl
  rw [e] at h
  exact h

lemma pval_rec : ∀ d < 25,
    ∑ i ∈ range (d + 1), eval.getD i 0 * (pval.getD (d - i) 0 : ℤ) = if d = 0 then 1 else 0 := by decide

lemma coeff_invE_pval : ∀ d < 25, coeff d (Pi.invE : PowerSeries ℤ) = (pval.getD d 0 : ℤ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    have h1 := congrArg (coeff d) E_mul_invE
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one] at h1
    have h2 := pval_rec d hd
    have e : ∀ i ∈ range (d + 1), coeff i (Pi.E1s : PowerSeries ℤ) = eval.getD i 0 :=
      fun i hi => coeff_E1s i (by rw [mem_range] at hi; omega)
    rw [sum_congr rfl (fun i hi => by rw [e i hi])] at h1
    rw [sum_range_succ'] at h1 h2
    have e2 : ∑ i ∈ range d, eval.getD (i + 1) 0 * coeff (d - (i + 1)) (Pi.invE : PowerSeries ℤ) =
        ∑ i ∈ range d, eval.getD (i + 1) 0 * (pval.getD (d - (i + 1)) 0 : ℤ) :=
      sum_congr rfl (fun i hi => by rw [mem_range] at hi; rw [ih (d - (i + 1)) (by omega) (by omega)])
    rw [e2] at h1
    have h0 : eval.getD 0 0 = 1 := by decide
    rw [h0, Nat.sub_zero, one_mul] at h1 h2
    split_ifs at h1 h2 <;> linarith

/-- **`p(k)` for `k ≤ 24`.** -/
theorem card_partition (k : ℕ) (hk : k < 25) : Fintype.card k.Partition = pval.getD k 0 := by
  have h := coeff_invE_pval k hk
  rw [Pi.coeff_invE] at h
  exact_mod_cast h

end GT
