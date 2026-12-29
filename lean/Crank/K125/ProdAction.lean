import Mathlib
/-! Lemma PA and PA′ (round 125, 13/12/2026), abstract part: a group of order 125 acting componentwise on X × Y is not
free when 125 does not divide |X| and Y has a point fixed by the whole group (PA: |X| = 25). The instance on the
partitions of 124 (X = 5-cores of 99, a5(99) = 75; Y = quotient tuples, y = ((1),…,(1))) is proved on paper. -/
namespace Crank.K125

theorem exists_ne_one_fix {G X : Type*} [Group G] [Fintype G] [MulAction G X] [Fintype X] [DecidableEq X]
    (hG : Fintype.card G = 125) (hX : Fintype.card X = 25) (x : X) :
    ∃ g : G, g ≠ 1 ∧ g • x = x := by
  classical
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  have ho : Fintype.card (MulAction.orbit G x) ≤ 25 := hX ▸ Fintype.card_subtype_le _
  have hs : 1 < Fintype.card (MulAction.stabilizer G x) := by
    by_contra hc
    push Not at hc
    have : Fintype.card (MulAction.orbit G x) * Fintype.card (MulAction.stabilizer G x) ≤ 25 * 1 :=
      Nat.mul_le_mul ho hc
    omega
  obtain ⟨⟨g, hg⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card hs 1
  refine ⟨g, fun h1 => hne (Subtype.ext h1), hg⟩

theorem not_free_prod {G X Y : Type*} [Group G] [Fintype G] [MulAction G X] [MulAction G Y] [Fintype X]
    [DecidableEq X] (hG : Fintype.card G = 125) (hX : Fintype.card X = 25) (x : X) (y : Y)
    (hy : ∀ g : G, g • y = y) : ∃ g : G, g ≠ 1 ∧ ∃ p : X × Y, g • p = p := by
  obtain ⟨g, hg, hgx⟩ := exists_ne_one_fix hG hX x
  exact ⟨g, hg, (x, y), Prod.ext hgx (hy g)⟩

end Crank.K125

namespace Crank.K125

/-- If every stabilizer is trivial, the order of the group divides the size of the set. -/
theorem dvd_card_of_free {G X : Type*} [Group G] [Fintype G] [MulAction G X] [Fintype X] [DecidableEq X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) : Fintype.card G ∣ Fintype.card X := by
  classical
  rw [MulAction.card_eq_sum_card_group_div_card_stabilizer G X]
  apply Finset.dvd_sum
  intro ω _
  have h1 : Fintype.card (MulAction.stabilizer G ω.out) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨1, fun ⟨g, hg⟩ => Subtype.ext (hfree g _ hg)⟩
  rw [h1, Nat.div_one]

/-- Lemma PA′: a group of order 125 acting componentwise on X × Y, with |X| not a multiple of 125 and a point of Y
fixed by the whole group, is not free. -/
theorem not_free_prod' {G X Y : Type*} [Group G] [Fintype G] [MulAction G X] [MulAction G Y] [Fintype X]
    [DecidableEq X] (hG : Fintype.card G = 125) (hX : ¬ 125 ∣ Fintype.card X) (y : Y)
    (hy : ∀ g : G, g • y = y) : ∃ g : G, g ≠ 1 ∧ ∃ p : X × Y, g • p = p := by
  by_contra hc
  push Not at hc
  apply hX
  rw [← hG]
  apply dvd_card_of_free
  intro g x hx
  by_contra hg1
  exact hc g hg1 (x, y) (Prod.ext hx (hy g))

end Crank.K125
