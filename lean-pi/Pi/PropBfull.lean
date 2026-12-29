import Mathlib
import Pi.PropBrot
import Pi.PropB
/-! # Proposition `prop:B`: the statistic `t_B` on `B` and its equidistribution

For `M ≡ 2, 3, 4 (mod 5)` and `B = {(κ'', Q) : 5|κ''| + |Q| = 5M, 5 ∣ |Q|}` (`SetB M`):
* `tB`: the rotation statistic of `Q` if `Q` is not constant; `f(κ'', ρ₀)` if `Q = (R, …, R)`, `ρ₀` the 5-core of `R`
  and `f` the linear form of Remark `rem:C125rule` (`fBM`);
* `bcEquiv`: the constant part of the fibre `t_B = v` is in bijection with `Σ_S {pairs of cores of total M − 5|S|, f ≡ v}`
  (`R ↔ (ρ₀, S)` by Littlewood);
* `tBEquiv`: **the fibres of `t_B` are in bijection with each other**, `{t_B = v} ≃ {t_B = w}`: on the constant part
  by the equidistribution of `f` on the pairs of each total (`Pi/PropB.lean`), on the non-constant part by rotation
  (`Pi/PropBrot.lean`). -/
namespace Abacus

open Finset Pi

/-- The linear form `f` of Remark `rem:C125rule` for the class `M mod 5`. -/
noncomputable def fBM (M : ℕ) (x : C4 × C4) : ℤ :=
  if M % 5 = 2 then fB2 x else if M % 5 = 3 then fB3 x else fB4 x

theorem card_fibre_fBM {M T : ℕ} (hM : M % 5 = 2 ∨ M % 5 = 3 ∨ M % 5 = 4) (hT : T % 5 = M % 5)
    (v w : ZMod 5) :
    ((pairsT T).filter (fun x => (fBM M x : ZMod 5) = v)).card =
      ((pairsT T).filter (fun x => (fBM M x : ZMod 5) = w)).card := by
  rcases hM with h | h | h
  · have e : ∀ x, fBM M x = fB2 x := fun x => by simp [fBM, h]
    simp only [e]; exact card_fibre_fB2 T (by omega) v w
  · have e : ∀ x, fBM M x = fB3 x := fun x => by simp [fBM, h]
    simp only [e]; exact card_fibre_fB3 T (by omega) v w
  · have e : ∀ x, fBM M x = fB4 x := fun x => by simp [fBM, h]
    simp only [e]; exact card_fibre_fB4 T (by omega) v w

/-- Pairs of charge vectors of total `T` with `f ≡ v`. -/
abbrev PF (M T : ℕ) (v : ZMod 5) : Type := ↥((pairsT T).filter (fun x => (fBM M x : ZMod 5) = v))

noncomputable def pfEquiv {M T : ℕ} (hM : M % 5 = 2 ∨ M % 5 = 3 ∨ M % 5 = 4) (hT : T % 5 = M % 5)
    (v w : ZMod 5) : PF M T v ≃ PF M T w :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact card_fibre_fBM hM hT v w)

/-- The statistic on the constant part: `f(κ'', ρ₀)`, `ρ₀` the 5-core of `R = Q_0`. -/
noncomputable def tBc {M : ℕ} (p : SetB M) : ZMod 5 := (fBM M (Phi p.1.1, Phi (core (p.1.2 0))) : ZMod 5)

/-- The constant part of `B`, fibre `t_B = v`. -/
def BcFibre (M : ℕ) (v : ZMod 5) : Type := {p : SetB M // IsConst p.1.2 ∧ tBc p = v}

/-- The 5-tuples `S` with `5|S| ≤ M`. -/
def Idx (M : ℕ) : Type := {S : Fin 5 → YoungDiagram // 5 * tsize S ≤ M}

lemma tsize_const {Q : Fin 5 → YoungDiagram} (h : IsConst Q) : tsize Q = 5 * (Q 0).card := by
  unfold tsize
  rw [Fin.sum_univ_five, h 1 0, h 2 0, h 3 0, h 4 0]
  ring

lemma phi_symm (c : C4) : Phi (coreEquiv.symm c).1 = c := coreEquiv.apply_symm_apply c

lemma symm_phi {κ : YoungDiagram} (h : IsCore 5 κ) : coreEquiv.symm (Phi κ) = ⟨κ, h⟩ :=
  coreEquiv.symm_apply_apply ⟨κ, h⟩

lemma lw_symm (ρ : {κ // IsCore 5 κ}) (S : Fin 5 → YoungDiagram) :
    core (littlewoodEquiv.symm (ρ, S)) = ρ.1 ∧ quot (littlewoodEquiv.symm (ρ, S)) = S := by
  have h := littlewoodEquiv.apply_symm_apply (ρ, S)
  have e : littlewoodEquiv (littlewoodEquiv.symm (ρ, S)) =
      (⟨core (littlewoodEquiv.symm (ρ, S)), isCore_core _⟩, quot (littlewoodEquiv.symm (ρ, S))) := rfl
  rw [e, Prod.mk.injEq] at h
  exact ⟨congrArg Subtype.val h.1, h.2⟩

lemma lw_core_quot (R : YoungDiagram) : littlewoodEquiv.symm (⟨core R, isCore_core R⟩, quot R) = R :=
  littlewoodEquiv.symm_apply_apply R

lemma size_pair {κ ρ : YoungDiagram} (hκ : IsCore 5 κ) (hρ : IsCore 5 ρ) :
    sizeP (Phi κ, Phi ρ) = 2 * ((κ.card + ρ.card : ℕ) : ℤ) := by
  unfold sizeP
  rw [size2_Phi hκ, size2_Phi hρ]
  push_cast
  ring

lemma size_symm (c : C4) : size2 c = 2 * ((coreEquiv.symm c).1.card : ℤ) := by
  have h := size2_Phi (coreEquiv.symm c).2
  rwa [phi_symm] at h

/-- `R ↔ (ρ₀, S)`: the constant part of the fibre `v` is a disjoint union over `S` of fibres of `f` on pairs. -/
noncomputable def bcEquiv (M : ℕ) (v : ZMod 5) : BcFibre M v ≃ Σ S : Idx M, PF M (M - 5 * tsize S.1) v where
  toFun p := by
    refine ⟨⟨quot (p.1.1.2 0), ?_⟩, ⟨(Phi p.1.1.1, Phi (core (p.1.1.2 0))), ?_⟩⟩
    · have h1 := p.1.2.2.1
      have h2 := tsize_const p.2.1
      have h3 := card_core_eq (p.1.1.2 0)
      unfold tsize at h2
      unfold weight at h3
      unfold tsize
      omega
    · rw [mem_filter, mem_pairsT]
      refine ⟨?_, p.2.2⟩
      have h1 := p.1.2.2.1
      have h2 := tsize_const p.2.1
      have h3 := card_core_eq (p.1.1.2 0)
      unfold tsize at h2
      unfold weight at h3
      rw [size_pair p.1.2.1 (isCore_core _)]
      unfold tsize
      dsimp only
      have hle : 5 * ∑ a : Fin 5, (quot (p.1.1.2 0) a).card ≤ M := by omega
      congr 2
      omega
  invFun q := by
    refine ⟨⟨((coreEquiv.symm q.2.1.1).1, fun _ => littlewoodEquiv.symm (coreEquiv.symm q.2.1.2, q.1.1)),
      (coreEquiv.symm q.2.1.1).2, ?_, ?_⟩, fun _ _ => rfl, ?_⟩
    · dsimp only
      have hx := mem_pairsT.1 (mem_filter.1 q.2.2).1
      have hc := card_core_eq (littlewoodEquiv.symm (coreEquiv.symm q.2.1.2, q.1.1))
      obtain ⟨e1, e2⟩ := lw_symm (coreEquiv.symm q.2.1.2) q.1.1
      rw [e1] at hc
      unfold weight at hc
      rw [e2] at hc
      unfold sizeP at hx
      rw [size_symm, size_symm] at hx
      have hS := q.1.2
      unfold tsize at hS hx
      rw [Fin.sum_univ_five]
      push_cast [hS] at hx
      have hS2 : ((∑ a : Fin 5, (q.1.1 a).card : ℕ) : ℤ) = ∑ a : Fin 5, ((q.1.1 a).card : ℤ) := Nat.cast_sum _ _
      omega
    · rw [Fin.sum_univ_five]
      exact ⟨_, by ring⟩
    · have hf := (mem_filter.1 q.2.2).2
      unfold tBc
      simp only
      rw [(lw_symm _ _).1, phi_symm, phi_symm]
      exact hf
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨⟨⟨κ, Q⟩, hκ, h1, h2⟩, hQ, hv⟩ := p
    simp only
    rw [symm_phi hκ, symm_phi (isCore_core _), lw_core_quot]
    refine Prod.ext rfl (funext fun i => (hQ i 0).symm)
  right_inv q := by
    obtain ⟨⟨S, hS⟩, ⟨x, hx⟩⟩ := q
    have e := lw_symm (coreEquiv.symm x.2) S
    have hS' : quot (littlewoodEquiv.symm (coreEquiv.symm x.2, S)) = S := e.2
    refine Sigma.ext (Subtype.ext hS') ?_
    refine (Subtype.heq_iff_coe_eq ?_).2 ?_
    · intro y
      simp only [hS']
    · simp only
      rw [phi_symm, e.1, phi_symm]

open Classical in
/-- **The statistic `t_B`**: rotation statistic of `Q` if `Q` is not constant, `f(κ'', ρ₀)` if it is. -/
noncomputable def tB {M : ℕ} (p : SetB M) : ZMod 5 := if IsConst p.1.2 then tBc p else rotStat p.1.2

open Classical in
noncomputable def tBSplit (M : ℕ) (v : ZMod 5) : {p : SetB M // tB p = v} ≃ BcFibre M v ⊕ BncFibre M v where
  toFun p := if h : IsConst p.1.1.2 then Sum.inl ⟨p.1, h, by have := p.2; simpa [tB, h] using this⟩
    else Sum.inr ⟨p.1, h, by have := p.2; simpa [tB, h] using this⟩
  invFun q := match q with
    | Sum.inl p => ⟨p.1, by simp [tB, p.2.1, p.2.2]⟩
    | Sum.inr p => ⟨p.1, by simp [tB, p.2.1, p.2.2]⟩
  left_inv p := by
    by_cases h : IsConst p.1.1.2 <;> simp [h]
  right_inv q := by
    rcases q with p | p
    · simp only [p.2.1, dite_true]; rfl
    · simp only [p.2.1, dite_false]; rfl

/-- **Proposition `prop:B`**: for `M ≡ 2, 3, 4 (mod 5)` the five fibres of `t_B` on `B` are in bijection. -/
noncomputable def tBEquiv (M : ℕ) (hM : M % 5 = 2 ∨ M % 5 = 3 ∨ M % 5 = 4) (v w : ZMod 5) :
    {p : SetB M // tB p = v} ≃ {p : SetB M // tB p = w} :=
  (tBSplit M v).trans <|
    (Equiv.sumCongr
      ((bcEquiv M v).trans <|
        (Equiv.sigmaCongrRight fun S => pfEquiv hM (by have := S.2; omega) v w).trans (bcEquiv M w).symm)
      ((rotFibreEquiv M v (w - v)).trans (Equiv.cast (by rw [add_sub_cancel])))).trans (tBSplit M w).symm

/-- **Proposition `prop:D`(a) with `t_B` of Proposition `prop:B`**: for `n = 25K + 24`, `K ≡ 2, 3, 4 (mod 5)`, and any
statistic `t_A` on `A₀`, the fibre `{λ ∈ cell (a, b) : T λ = v}` is in bijection with `t_A⁻¹(v) ⊔ t_B⁻¹(w)` for every `w`:
the part `5 ∣ w` of every fibre is the same up to bijection. What is left for C125 is an equidistributed `t_A`. -/
noncomputable def fibreEquivB (K : ℕ) (hK : K % 5 = 2 ∨ K % 5 = 3 ∨ K % 5 = 4) (a b : ZMod 5)
    (tA : SetA (5 * K + 4) 0 → ZMod 5) (v w : ZMod 5) :
    {μ : Cell (25 * K + 24) a b // statT K a b tA tB μ = v} ≃ {x // tA x = v} ⊕ {y : SetB K // tB y = w} :=
  (fibreEquiv K a b tA tB v).trans (Equiv.sumCongr (Equiv.refl _) (tBEquiv K hK v w))

end Abacus
