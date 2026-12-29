import Mathlib.Tactic
/-! # K125: the charge box of `S125.cnt` contains every 5-core of size `≤ 3119`

With `c₄ = -(c₀+c₁+c₂+c₃)`, twice the size is `5∑cᵢ² + 2∑ i cᵢ = ∑ (5cᵢ² + 2(i-2)cᵢ)`, a sum of non-negative
integers; so each term is at most `6238`, which forces `|cᵢ| ≤ 36`. -/
namespace Crank.K125.S125

lemma term_nonneg (x k : ℤ) (hk1 : -2 ≤ k) (hk2 : k ≤ 2) : 0 ≤ 5 * x ^ 2 + 2 * k * x := by
  rcases le_or_gt 1 x with hx | hx
  · nlinarith
  · rcases le_or_gt x (-1) with hy | hy
    · nlinarith
    · have : x = 0 := by omega
      subst this; simp

lemma term_bound (x k : ℤ) (hk1 : -2 ≤ k) (hk2 : k ≤ 2) (h : 5 * x ^ 2 + 2 * k * x ≤ 6238) :
    -36 ≤ x ∧ x ≤ 36 := by
  constructor <;> by_contra hc <;> push Not at hc <;> nlinarith

theorem box_covers (c0 c1 c2 c3 : ℤ)
    (h : 5 * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + (c0 + c1 + c2 + c3) ^ 2)
      + 2 * (c1 + 2 * c2 + 3 * c3 + 4 * (-(c0 + c1 + c2 + c3))) ≤ 2 * 3119) :
    (-36 ≤ c0 ∧ c0 ≤ 36) ∧ (-36 ≤ c1 ∧ c1 ≤ 36) ∧ (-36 ≤ c2 ∧ c2 ≤ 36) ∧ (-36 ≤ c3 ∧ c3 ≤ 36) := by
  have t0 := term_nonneg c0 (-2) (by norm_num) (by norm_num)
  have t1 := term_nonneg c1 (-1) (by norm_num) (by norm_num)
  have t2 := term_nonneg c2 0 (by norm_num) (by norm_num)
  have t3 := term_nonneg c3 1 (by norm_num) (by norm_num)
  have t4 := term_nonneg (-(c0 + c1 + c2 + c3)) 2 (by norm_num) (by norm_num)
  refine ⟨term_bound c0 (-2) (by norm_num) (by norm_num) ?_, term_bound c1 (-1) (by norm_num) (by norm_num) ?_,
    term_bound c2 0 (by norm_num) (by norm_num) ?_, term_bound c3 1 (by norm_num) (by norm_num) ?_⟩ <;>
    nlinarith

end Crank.K125.S125
