import Mathlib
import Pi.Garvan33
/-! # Proposition `prop:AB`, Steps 2–3: the part `5 ∤ w` of a Garvan cell is `A_b`

For `n = 5N + 4` and a Garvan cell `(a, b)`, the partitions `λ ⊢ n` with `5 ∤ w(λ)` (`w = Σ_a |λ_a|`, the 5-weight) in
the cell `(a, b)` are in bijection, without choices, with
`A_b = {(κ', Q) : κ' a 5-core, |κ'| + |Q| = N, 5 ∤ |Q|, Σ_a a|Q_a| ≡ b}`:
`λ ↦ (γ κ, Q)` with `(κ, Q)` the 5-core and 5-quotient of `λ` and `γ = θ_i⁻¹`, `3i ≡ a` (`partAEquiv`). The set `A_b`
does not depend on `a`. -/
namespace Abacus

open Finset Pi

/-- The 5-weight `w = Σ_a |λ_a|`. -/
noncomputable def weight (μ : YoungDiagram) : ℕ := ∑ a : Fin 5, (quot μ a).card

lemma card_core_eq (μ : YoungDiagram) : (core μ).card + 5 * weight μ = μ.card := (card_eq_core_add_quot μ).symm

/-- The index `i` with `3i ≡ a (mod 5)`. -/
def idx (a : ZMod 5) : Fin 5 := ⟨(2 * a.val) % 5, Nat.mod_lt _ (by norm_num)⟩

lemma cast_eq_iff_idx (a : ZMod 5) (x : ℤ) : (x : ZMod 5) = a ↔ (x - 3 * ((idx a : ℕ) : ℤ)) % 5 = 0 := by
  have hv := ZMod.val_lt a
  have ha : (((a.val : ℕ) : ℤ) : ZMod 5) = a := by simp
  have key : (x : ZMod 5) = a ↔ (x : ZMod 5) = (((a.val : ℕ) : ℤ) : ZMod 5) := by rw [ha]
  rw [key, ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp only [idx]
  omega

/-- `γ = θ_i⁻¹` on a 5-core. -/
noncomputable def gammaCore (i : Fin 5) (κ : YoungDiagram) : YoungDiagram := (coreEquiv.symm (thetaInv i (Phi κ))).1

/-- `θ_i` on a 5-core. -/
noncomputable def thetaCore (i : Fin 5) (κ : YoungDiagram) : YoungDiagram := (coreEquiv.symm (thetaC i (Phi κ))).1

lemma isCore_gammaCore (i : Fin 5) (κ : YoungDiagram) : IsCore 5 (gammaCore i κ) := (coreEquiv.symm _).2

lemma isCore_thetaCore (i : Fin 5) (κ : YoungDiagram) : IsCore 5 (thetaCore i κ) := (coreEquiv.symm _).2

lemma card_thetaCore (i : Fin 5) {κ : YoungDiagram} (hκ : IsCore 5 κ) :
    (thetaCore i κ).card = 5 * κ.card + 4 := by
  have h := coreEquiv_size2 (coreEquiv.symm (thetaC i (Phi κ)))
  rw [Equiv.apply_symm_apply, size2_thetaC, size2_Phi hκ] at h
  have : ((thetaCore i κ).card : ℤ) = 5 * κ.card + 4 := by unfold thetaCore; linarith
  exact_mod_cast this

lemma crank_thetaCore (i : Fin 5) (κ : YoungDiagram) : (crankC (Phi (thetaCore i κ)) - 3 * (i : ℤ)) % 5 = 0 := by
  unfold thetaCore; rw [Phi_symm]; exact crank_thetaC i _

lemma theta_gamma (i : Fin 5) {κ : YoungDiagram} (hκ : IsCore 5 κ) {k : ℕ} (hk : κ.card = 5 * k + 4)
    (hc : (crankC (Phi κ) - 3 * (i : ℤ)) % 5 = 0) :
    thetaC i (thetaInv i (Phi κ)) = Phi κ := by
  have hs := size2_Phi hκ
  rw [hk] at hs
  exact thetaC_thetaInv i hc (lin_of_size2 (m := k) (by rw [hs]; push_cast; ring))

lemma card_gammaCore (i : Fin 5) {κ : YoungDiagram} (hκ : IsCore 5 κ) {k : ℕ} (hk : κ.card = 5 * k + 4)
    (hc : (crankC (Phi κ) - 3 * (i : ℤ)) % 5 = 0) : (gammaCore i κ).card = k := by
  have h := coreEquiv_size2 (coreEquiv.symm (thetaInv i (Phi κ)))
  rw [Equiv.apply_symm_apply] at h
  have ht := size2_thetaC i (thetaInv i (Phi κ))
  rw [theta_gamma i hκ hk hc, size2_Phi hκ, hk] at ht
  have : ((gammaCore i κ).card : ℤ) = k := by unfold gammaCore; push_cast at ht; linarith
  exact_mod_cast this

lemma thetaCore_gammaCore (i : Fin 5) {κ : YoungDiagram} (hκ : IsCore 5 κ) {k : ℕ} (hk : κ.card = 5 * k + 4)
    (hc : (crankC (Phi κ) - 3 * (i : ℤ)) % 5 = 0) : thetaCore i (gammaCore i κ) = κ := by
  unfold thetaCore gammaCore
  rw [Phi_symm, theta_gamma i hκ hk hc]
  have : coreEquiv.symm (Phi κ) = ⟨κ, hκ⟩ := coreEquiv.symm_apply_eq.2 rfl
  rw [this]

lemma gammaCore_thetaCore (i : Fin 5) {κ : YoungDiagram} (hκ : IsCore 5 κ) : gammaCore i (thetaCore i κ) = κ := by
  unfold thetaCore gammaCore
  rw [Phi_symm, thetaInv_thetaC]
  have : coreEquiv.symm (Phi κ) = ⟨κ, hκ⟩ := coreEquiv.symm_apply_eq.2 rfl
  rw [this]

/-- The sum `Σ_a a|Q_a|` of a 5-tuple of partitions. -/
def wsum (Q : Fin 5 → YoungDiagram) : ℤ := ∑ a : Fin 5, (a : ℤ) * (Q a).card

/-- The part `5 ∤ w` of the Garvan cell `(a, b)` of `n`. -/
def PartA (n : ℕ) (a b : ZMod 5) : Type :=
  {μ : YoungDiagram // μ.card = n ∧ ¬ 5 ∣ weight μ ∧ garvanCell μ = (a, b)}

/-- `A_b`: pairs (5-core, 5-tuple) with `|κ'| + |Q| = N`, `5 ∤ |Q|`, `Σ_a a|Q_a| ≡ b`. -/
def SetA (N : ℕ) (b : ZMod 5) : Type :=
  {p : YoungDiagram × (Fin 5 → YoungDiagram) //
    IsCore 5 p.1 ∧ p.1.card + ∑ a : Fin 5, (p.2 a).card = N ∧ ¬ 5 ∣ ∑ a : Fin 5, (p.2 a).card ∧ (wsum p.2 : ZMod 5) = b}

lemma cell_iff {μ : YoungDiagram} (hw : ¬ 5 ∣ weight μ) (a b : ZMod 5) :
    garvanCell μ = (a, b) ↔ (crankC (Phi (core μ)) - 3 * ((idx a : ℕ) : ℤ)) % 5 = 0 ∧ (wsum (quot μ) : ZMod 5) = b := by
  have hw' : ¬ (5 : ℤ) ∣ ∑ a : Fin 5, ((quot μ a).card : ℤ) := by
    rw [show ∑ a : Fin 5, ((quot μ a).card : ℤ) = ((weight μ : ℕ) : ℤ) by unfold weight; push_cast; rfl]
    exact_mod_cast hw
  rw [garvanCell_of_not_dvd hw', Prod.mk.injEq, cast_eq_iff_idx]
  rfl

/-- **Proposition `prop:AB`, Steps 2–3**: for `n = 5N + 4`, the part `5 ∤ w` of the Garvan cell `(a, b)` is in
bijection with `A_b` through `λ ↦ (γ κ, Q)`. -/
noncomputable def partAEquiv (N : ℕ) (a b : ZMod 5) : PartA (5 * N + 4) a b ≃ SetA N b where
  toFun μ := ⟨(gammaCore (idx a) (core μ.1), quot μ.1), by
    obtain ⟨μ, hn, hw, hcell⟩ := μ
    obtain ⟨hc, hb⟩ := (cell_iff hw a b).1 hcell
    have hcard := card_core_eq μ
    have hle : weight μ ≤ N := by omega
    have hk : (core μ).card = 5 * (N - weight μ) + 4 := by omega
    refine ⟨isCore_gammaCore _ _, ?_, hw, hb⟩
    simp only
    rw [card_gammaCore _ (isCore_core μ) hk hc]
    unfold weight at hle ⊢
    omega⟩
  invFun p := ⟨littlewoodEquiv.symm (⟨thetaCore (idx a) p.1.1, isCore_thetaCore _ _⟩, p.1.2), by
    obtain ⟨⟨κ', Q⟩, hκ', hN, hw, hb⟩ := p
    set μ := littlewoodEquiv.symm (⟨thetaCore (idx a) κ', isCore_thetaCore _ _⟩, Q)
    have hl : littlewoodEquiv μ = (⟨thetaCore (idx a) κ', isCore_thetaCore _ _⟩, Q) := Equiv.apply_symm_apply _ _
    have hcore : core μ = thetaCore (idx a) κ' := congrArg (fun x => x.1.1) hl
    have hquot : quot μ = Q := congrArg Prod.snd hl
    have hwμ : weight μ = ∑ a : Fin 5, (Q a).card := by unfold weight; rw [hquot]
    have hcard := card_core_eq μ
    rw [hcore, card_thetaCore _ hκ'] at hcard
    refine ⟨by simp only at hN hcard ⊢; omega, by rw [hwμ]; exact hw, ?_⟩
    rw [cell_iff (by rw [hwμ]; exact hw), hcore, hquot]
    exact ⟨crank_thetaCore _ _, hb⟩⟩
  left_inv μ := by
    obtain ⟨μ, hn, hw, hcell⟩ := μ
    obtain ⟨hc, hb⟩ := (cell_iff hw a b).1 hcell
    have hcard := card_core_eq μ
    have hk : (core μ).card = 5 * (N - weight μ) + 4 := by omega
    apply Subtype.ext
    simp only
    apply littlewoodEquiv.symm_apply_eq.2
    refine Prod.ext (Subtype.ext ?_) rfl
    exact thetaCore_gammaCore _ (isCore_core μ) hk hc
  right_inv p := by
    obtain ⟨⟨κ', Q⟩, hκ', hN, hw, hb⟩ := p
    apply Subtype.ext
    set μ := littlewoodEquiv.symm (⟨thetaCore (idx a) κ', isCore_thetaCore _ _⟩, Q)
    have hl : littlewoodEquiv μ = (⟨thetaCore (idx a) κ', isCore_thetaCore _ _⟩, Q) := Equiv.apply_symm_apply _ _
    have hcore : core μ = thetaCore (idx a) κ' := congrArg (fun x => x.1.1) hl
    have hquot : quot μ = Q := congrArg Prod.snd hl
    simp only
    rw [hcore, hquot, gammaCore_thetaCore _ hκ']

/-! ## The part `5 ∣ w`: `B` through `γ²` -/

/-- The part `5 ∣ w` of the Garvan cell `(a, b)` of `n`. -/
def PartB (n : ℕ) (a b : ZMod 5) : Type :=
  {μ : YoungDiagram // μ.card = n ∧ 5 ∣ weight μ ∧ garvanCell μ = (a, b)}

/-- `B`: pairs (5-core, 5-tuple) with `|κ''| + |Q|/5 = M`, `5 ∣ |Q|`. -/
def SetB (M : ℕ) : Type :=
  {p : YoungDiagram × (Fin 5 → YoungDiagram) //
    IsCore 5 p.1 ∧ 5 * p.1.card + ∑ a : Fin 5, (p.2 a).card = 5 * M ∧ 5 ∣ ∑ a : Fin 5, (p.2 a).card}

/-- The second index `j`, with `3j + e_i ≡ b`. -/
def idx2 (a b : ZMod 5) : Fin 5 := idx (b - (eG (idx a) : ZMod 5))

lemma cell_iff_B {μ : YoungDiagram} (hw : 5 ∣ weight μ) (a b : ZMod 5) :
    garvanCell μ = (a, b) ↔ (crankC (Phi (core μ)) - 3 * ((idx a : ℕ) : ℤ)) % 5 = 0 ∧
      ((Phi (core μ)).c2 - 3 * ((idx2 a b : ℕ) : ℤ) - eG (idx a)) % 5 = 0 := by
  have hw' : (5 : ℤ) ∣ ∑ a : Fin 5, ((quot μ a).card : ℤ) := by
    rw [show ∑ a : Fin 5, ((quot μ a).card : ℤ) = ((weight μ : ℕ) : ℤ) by unfold weight; push_cast; rfl]
    exact_mod_cast hw
  rw [garvanCell_of_dvd hw', Prod.mk.injEq, cast_eq_iff_idx]
  apply and_congr Iff.rfl
  have key : ((Phi (core μ)).c2 : ZMod 5) = b ↔
      (((Phi (core μ)).c2 - eG (idx a) : ℤ) : ZMod 5) = b - (eG (idx a) : ZMod 5) := by
    push_cast; constructor <;> intro h <;> [rw [h]; linear_combination h]
  rw [key, cast_eq_iff_idx, idx2]
  constructor <;> intro h <;> omega

lemma lin_gamma (i : Fin 5) {κ : YoungDiagram} (hκ : IsCore 5 κ) {k : ℕ} (hk : κ.card = 5 * (5 * k + 4) + 4)
    (hc : (crankC (Phi κ) - 3 * (i : ℤ)) % 5 = 0) : (lin (Phi (gammaCore i κ)) - 4) % 5 = 0 := by
  have h := card_gammaCore i hκ hk hc
  have hs := size2_Phi (isCore_gammaCore i κ)
  rw [h] at hs
  exact lin_of_size2 (m := k) (by rw [hs]; push_cast; ring)

lemma crank_gamma (i j : Fin 5) {κ : YoungDiagram} (hκ : IsCore 5 κ) {k : ℕ} (hk : κ.card = 5 * (5 * k + 4) + 4)
    (hc : (crankC (Phi κ) - 3 * (i : ℤ)) % 5 = 0) (h2 : ((Phi κ).c2 - 3 * (j : ℤ) - eG i) % 5 = 0) :
    (crankC (Phi (gammaCore i κ)) - 3 * (j : ℤ)) % 5 = 0 := by
  have hl := lin_gamma i hκ hk hc
  have h1 := c2_thetaC i hl
  have hP : Phi (gammaCore i κ) = thetaInv i (Phi κ) := Phi_symm _
  rw [hP, theta_gamma i hκ hk hc] at h1
  rw [hP] at hl ⊢
  omega

/-- **Proposition `prop:AB`, Step 4**: for `n = 25M + 24`, the part `5 ∣ w` of the Garvan cell `(a, b)` is in
bijection with `B` through `λ ↦ (γ² κ, Q)` (Garvan 2001, Theorem 3.3, in the form of `Pi.card_cell_ij`). -/
noncomputable def partBEquiv (M : ℕ) (a b : ZMod 5) : PartB (25 * M + 24) a b ≃ SetB M where
  toFun μ := ⟨(gammaCore (idx2 a b) (gammaCore (idx a) (core μ.1)), quot μ.1), by
    obtain ⟨μ, hn, hw, hcell⟩ := μ
    obtain ⟨hc, h2⟩ := (cell_iff_B hw a b).1 hcell
    obtain ⟨w', hw'⟩ := hw
    have hcard := card_core_eq μ
    have hk : (core μ).card = 5 * (5 * (M - w') + 4) + 4 := by omega
    have hc2 := crank_gamma _ _ (isCore_core μ) hk hc h2
    have hk1 := card_gammaCore _ (isCore_core μ) hk hc
    have hk2 := card_gammaCore _ (isCore_gammaCore _ _) hk1 hc2
    refine ⟨isCore_gammaCore _ _, ?_, ⟨w', ?_⟩⟩
    · simp only
      rw [hk2]
      unfold weight at hw' hcard
      omega
    · unfold weight at hw'; exact hw'⟩
  invFun p := ⟨littlewoodEquiv.symm
      (⟨thetaCore (idx a) (thetaCore (idx2 a b) p.1.1), isCore_thetaCore _ _⟩, p.1.2), by
    obtain ⟨⟨κ'', Q⟩, hκ'', hM, hw⟩ := p
    set μ := littlewoodEquiv.symm (⟨thetaCore (idx a) (thetaCore (idx2 a b) κ''), isCore_thetaCore _ _⟩, Q)
    have hl : littlewoodEquiv μ = (⟨thetaCore (idx a) (thetaCore (idx2 a b) κ''), isCore_thetaCore _ _⟩, Q) :=
      Equiv.apply_symm_apply _ _
    have hcore : core μ = thetaCore (idx a) (thetaCore (idx2 a b) κ'') := congrArg (fun x => x.1.1) hl
    have hquot : quot μ = Q := congrArg Prod.snd hl
    have hwμ : weight μ = ∑ a : Fin 5, (Q a).card := by unfold weight; rw [hquot]
    have hcard := card_core_eq μ
    rw [hcore, card_thetaCore _ (isCore_thetaCore _ _), card_thetaCore _ hκ''] at hcard
    refine ⟨by simp only at hM hcard ⊢; omega, by rw [hwμ]; exact hw, ?_⟩
    rw [cell_iff_B (by rw [hwμ]; exact hw), hcore]
    refine ⟨crank_thetaCore _ _, ?_⟩
    have hl1 : (lin (thetaC (idx2 a b) (Phi κ'')) - 4) % 5 = 0 := lin_thetaC _ _
    have h1 := c2_thetaC (idx a) hl1
    have h2 := crank_thetaC (idx2 a b) (Phi κ'')
    unfold thetaCore
    rw [Phi_symm, Phi_symm]
    omega⟩
  left_inv μ := by
    obtain ⟨μ, hn, hw, hcell⟩ := μ
    obtain ⟨hc, h2⟩ := (cell_iff_B hw a b).1 hcell
    obtain ⟨w', hw'⟩ := hw
    have hcard := card_core_eq μ
    have hk : (core μ).card = 5 * (5 * (M - w') + 4) + 4 := by omega
    have hc2 := crank_gamma _ _ (isCore_core μ) hk hc h2
    have hk1 := card_gammaCore _ (isCore_core μ) hk hc
    apply Subtype.ext
    simp only
    apply littlewoodEquiv.symm_apply_eq.2
    refine Prod.ext (Subtype.ext ?_) rfl
    show thetaCore (idx a) (thetaCore (idx2 a b) (gammaCore (idx2 a b) (gammaCore (idx a) (core μ)))) = core μ
    rw [thetaCore_gammaCore _ (isCore_gammaCore _ _) hk1 hc2, thetaCore_gammaCore _ (isCore_core μ) hk hc]
  right_inv p := by
    obtain ⟨⟨κ'', Q⟩, hκ'', hM, hw⟩ := p
    apply Subtype.ext
    set μ := littlewoodEquiv.symm (⟨thetaCore (idx a) (thetaCore (idx2 a b) κ''), isCore_thetaCore _ _⟩, Q)
    have hl : littlewoodEquiv μ = (⟨thetaCore (idx a) (thetaCore (idx2 a b) κ''), isCore_thetaCore _ _⟩, Q) :=
      Equiv.apply_symm_apply _ _
    have hcore : core μ = thetaCore (idx a) (thetaCore (idx2 a b) κ'') := congrArg (fun x => x.1.1) hl
    have hquot : quot μ = Q := congrArg Prod.snd hl
    simp only
    rw [hcore, hquot, gammaCore_thetaCore _ (isCore_thetaCore _ _), gammaCore_thetaCore _ hκ'']

/-- The Garvan cell `(a, b)` of `n`. -/
def Cell (n : ℕ) (a b : ZMod 5) : Type := {μ : YoungDiagram // μ.card = n ∧ garvanCell μ = (a, b)}

def cellToA (K : ℕ) (a b : ZMod 5) :
    {μ : Cell (25 * K + 24) a b // ¬ 5 ∣ weight μ.1} ≃ PartA (5 * (5 * K + 4) + 4) a b where
  toFun x := ⟨x.1.1, by have := x.1.2.1; omega, x.2, x.1.2.2⟩
  invFun y := ⟨⟨y.1, by have := y.2.1; omega, y.2.2.2⟩, y.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def cellToB (K : ℕ) (a b : ZMod 5) :
    {μ : Cell (25 * K + 24) a b // ¬ ¬ 5 ∣ weight μ.1} ≃ PartB (25 * K + 24) a b where
  toFun x := ⟨x.1.1, x.1.2.1, not_not.1 x.2, x.1.2.2⟩
  invFun y := ⟨⟨y.1, y.2.1, y.2.2.2⟩, not_not.2 y.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
/-- **Proposition `prop:AB`** (the bijection): for `n = 25K + 24` every Garvan cell `(a, b)` is in bijection, without
choices, with `A_b ⊔ B` (`N = 5K + 4`, `M = K`); `A_b` does not depend on `a`, and `B` on neither. -/
noncomputable def cellEquiv (K : ℕ) (a b : ZMod 5) : Cell (25 * K + 24) a b ≃ SetA (5 * K + 4) b ⊕ SetB K :=
  (Equiv.sumCompl (fun μ : Cell (25 * K + 24) a b => ¬ 5 ∣ weight μ.1)).symm.trans
    (Equiv.sumCongr ((cellToA K a b).trans (partAEquiv (5 * K + 4) a b))
      ((cellToB K a b).trans (partBEquiv K a b)))

end Abacus
