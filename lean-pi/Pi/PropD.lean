import Mathlib
import Pi.PropAB
/-! # Proposition `prop:D`(a): a statistic on `A₀` and one on `B` give a crank modulo 125 refining Garvan's

* `rho`: the rotation of the components `Q_i ↦ Q_{i+c}` with `c|Q| ≡ b` (`5 ∤ |Q|`) is a bijection `A_b ≃ A₀`
  (`wsum_rot`: `Σ_i i|Q_{i+c}| ≡ Σ_i i|Q_i| − c|Q|`);
* `fibreEquiv`: for `n = 25K + 24`, statistics `t_A : A₀ → ℤ/5` and `t_B : B → ℤ/5`, and the statistic
  `T = t_A ∘ ρ_b ∘ Φ` on the part `5 ∤ w`, `t_B ∘ Φ` on the part `5 ∣ w` of the Garvan cell `(a, b)`, the fibre
  `{λ ∈ cell (a, b) : T λ = v}` is in bijection with `t_A⁻¹(v) ⊔ t_B⁻¹(v)`. So if `t_A` and `t_B` are equidistributed
  (fibres of `|A₀|/5` and `|B|/5` elements), `(garvan₂₅, T)` has fibres of `|A₀|/5 + |B|/5 = p(n)/125` elements: the
  counting of Proposition `prop:D`(a). -/
namespace Abacus

open Finset Pi

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `|Q|` of a 5-tuple. -/
def tsize (Q : Fin 5 → YoungDiagram) : ℕ := ∑ a : Fin 5, (Q a).card

/-- `ZMod 5` is `Fin 5`. -/
def toFin (c : ZMod 5) : Fin 5 := c

/-- Rotation of the components by `c`. -/
def rot (c : ZMod 5) (Q : Fin 5 → YoungDiagram) : Fin 5 → YoungDiagram := fun i => Q (i + toFin c)

lemma tsize_rot (c : ZMod 5) (Q : Fin 5 → YoungDiagram) : tsize (rot c Q) = tsize Q := by
  unfold tsize rot
  exact Fintype.sum_equiv (Equiv.addRight (toFin c)) _ _ (fun _ => rfl)

lemma rot_rot (c d : ZMod 5) (Q : Fin 5 → YoungDiagram) : rot c (rot d Q) = rot (c + d) Q := by
  funext i
  show Q (i + toFin c + toFin d) = Q (i + toFin (c + d))
  rw [add_assoc]
  rfl

lemma rot_zero (Q : Fin 5 → YoungDiagram) : rot 0 Q = Q := by
  funext i
  show Q (i + toFin 0) = Q i
  rw [show toFin 0 = 0 from rfl, add_zero]

lemma wsum_cast (Q : Fin 5 → YoungDiagram) :
    (wsum Q : ZMod 5) = ∑ i : Fin 5, ((i : ℕ) : ZMod 5) * (Q i).card := by
  unfold wsum
  push_cast
  rfl

lemma val_sub_cast (j : Fin 5) (c : ZMod 5) : (((j - toFin c : Fin 5) : ℕ) : ZMod 5) = ((j : ℕ) : ZMod 5) - c := by
  fin_cases j <;> fin_cases c <;> rfl

lemma wsum_rot (c : ZMod 5) (Q : Fin 5 → YoungDiagram) :
    (wsum (rot c Q) : ZMod 5) = wsum Q - c * tsize Q := by
  rw [wsum_cast, wsum_cast, tsize]
  unfold rot
  rw [show (∑ i : Fin 5, ((i : ℕ) : ZMod 5) * ((Q (i + toFin c)).card : ZMod 5)) =
      ∑ j : Fin 5, (((j - toFin c : Fin 5) : ℕ) : ZMod 5) * ((Q j).card : ZMod 5) from
    Fintype.sum_equiv (Equiv.addRight (toFin c)) _ _ (fun i => by simp)]
  simp only [val_sub_cast]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Fintype.sum_congr _ _ (fun j => by ring)

lemma tsize_unit {Q : Fin 5 → YoungDiagram} (h : ¬ 5 ∣ tsize Q) : (tsize Q : ZMod 5) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; exact h

/-- The shift `c = b |Q|⁻¹`. -/
noncomputable def shift (b : ZMod 5) (Q : Fin 5 → YoungDiagram) : ZMod 5 := b * (tsize Q : ZMod 5)⁻¹

/-- **`ρ_b : A_b ≃ A₀`**, the rotation of the components by `c` with `c|Q| ≡ b`. -/
noncomputable def rho (N : ℕ) (b : ZMod 5) : SetA N b ≃ SetA N 0 where
  toFun p := ⟨(p.1.1, rot (shift b p.1.2) p.1.2), p.2.1, by
      simp only; rw [show ∑ a : Fin 5, (rot (shift b p.1.2) p.1.2 a).card = tsize (rot (shift b p.1.2) p.1.2) from rfl,
        tsize_rot]; exact p.2.2.1, by
      simp only; rw [show ∑ a : Fin 5, (rot (shift b p.1.2) p.1.2 a).card = tsize (rot (shift b p.1.2) p.1.2) from rfl,
        tsize_rot]; exact p.2.2.2.1, by
      rw [wsum_rot, p.2.2.2.2, shift, mul_assoc, inv_mul_cancel₀ (tsize_unit p.2.2.2.1), mul_one, sub_self]⟩
  invFun p := ⟨(p.1.1, rot (-shift b p.1.2) p.1.2), p.2.1, by
      simp only; rw [show ∑ a : Fin 5, (rot (-shift b p.1.2) p.1.2 a).card = tsize (rot (-shift b p.1.2) p.1.2) from rfl,
        tsize_rot]; exact p.2.2.1, by
      simp only; rw [show ∑ a : Fin 5, (rot (-shift b p.1.2) p.1.2 a).card = tsize (rot (-shift b p.1.2) p.1.2) from rfl,
        tsize_rot]; exact p.2.2.2.1, by
      rw [wsum_rot, p.2.2.2.2, shift, neg_mul, mul_assoc, inv_mul_cancel₀ (tsize_unit p.2.2.2.1), mul_one, zero_sub,
        neg_neg]⟩
  left_inv p := by
    apply Subtype.ext
    simp only
    rw [shift, shift, tsize_rot, rot_rot, neg_add_cancel, rot_zero]
  right_inv p := by
    apply Subtype.ext
    simp only
    rw [shift, shift, tsize_rot, rot_rot, add_neg_cancel, rot_zero]

/-- The statistic `T` on the Garvan cell `(a, b)` of `25K + 24`. -/
noncomputable def statT (K : ℕ) (a b : ZMod 5) (tA : SetA (5 * K + 4) 0 → ZMod 5) (tB : SetB K → ZMod 5)
    (μ : Cell (25 * K + 24) a b) : ZMod 5 :=
  Sum.elim (fun x => tA (rho (5 * K + 4) b x)) tB (cellEquiv K a b μ)

/-- **Proposition `prop:D`(a)**, fibre by fibre: `{λ ∈ cell (a, b) : T λ = v} ≃ t_A⁻¹(v) ⊔ t_B⁻¹(v)`. -/
noncomputable def fibreEquiv (K : ℕ) (a b : ZMod 5) (tA : SetA (5 * K + 4) 0 → ZMod 5) (tB : SetB K → ZMod 5)
    (v : ZMod 5) :
    {μ : Cell (25 * K + 24) a b // statT K a b tA tB μ = v} ≃ {x // tA x = v} ⊕ {y // tB y = v} :=
  ((cellEquiv K a b).subtypeEquiv (p := fun μ => statT K a b tA tB μ = v)
      (q := fun z => Sum.elim (fun x => tA (rho (5 * K + 4) b x)) tB z = v) (fun _ => Iff.rfl)).trans
    ((Equiv.subtypeSum).trans
      (Equiv.sumCongr ((rho (5 * K + 4) b).subtypeEquiv (fun _ => Iff.rfl)) (Equiv.refl _)))

end Abacus
