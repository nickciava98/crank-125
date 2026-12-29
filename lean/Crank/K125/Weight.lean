import Crank.K125.ProdAction
/-! Theorem W (round 125, 13/12/2026), abstract part: a free action of a finite group that preserves a function `w`
has every fibre of `w` of size divisible by the order of the group. Instance (on paper, exact counts in
`scripts/k23/weight_fibers_out`): `X = P_n`, `w` = the 5-weight (size of the 5-quotient), fibre sizes
`a_5(n - 5m) * r_5(m)`; at `n = 99` the fibre `m = 0` has 75 elements mod 125, at `n = 124` the fibre `m = 2` has
75 mod 125, so no group of order 125 acting freely on `P_99` or `P_124` preserves the 5-weight. -/
namespace Crank.K125

/-- The fibre of `w` over `m`, as a type with the restricted action. -/
@[instance_reducible] def fibreAction {G X M : Type*} [Group G] [MulAction G X] (w : X → M)
    (hw : ∀ (g : G) (x : X), w (g • x) = w x) (m : M) : MulAction G {x : X // w x = m} where
  smul g x := ⟨g • x.1, (hw g x.1).trans x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

/-- **Theorem W, abstract part.** If `G` acts freely on `X` and preserves `w`, then `|G|` divides every fibre. -/
theorem dvd_card_fibre_of_free {G X M : Type*} [Group G] [Fintype G] [MulAction G X] [Fintype X]
    [DecidableEq X] (w : X → M) (m : M) [DecidablePred fun x => w x = m]
    (hw : ∀ (g : G) (x : X), w (g • x) = w x) (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Fintype.card G ∣ Fintype.card {x : X // w x = m} := by
  let := fibreAction w hw m
  exact dvd_card_of_free fun g x hx => hfree g x.1 (congrArg Subtype.val hx)

/-- Contrapositive form used in the notes: a fibre whose size is not a multiple of `|G|` gives a nontrivial
element with a fixed point. -/
theorem not_free_of_fibre {G X M : Type*} [Group G] [Fintype G] [MulAction G X] [Fintype X]
    [DecidableEq X] (w : X → M) (m : M) [DecidablePred fun x => w x = m]
    (hw : ∀ (g : G) (x : X), w (g • x) = w x)
    (hm : ¬ Fintype.card G ∣ Fintype.card {x : X // w x = m}) : ∃ g : G, g ≠ 1 ∧ ∃ x : X, g • x = x := by
  by_contra hc
  push Not at hc
  exact hm (dvd_card_fibre_of_free w m hw fun g x hx => by
    by_contra hg
    exact hc g hg x hx)

end Crank.K125
