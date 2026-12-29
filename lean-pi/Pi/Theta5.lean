import Pi.Abacus
/-! # The maps `θ_i` of GKS 1990 on 5-cores: `a₅(5m + 4) = 5 a₅(m)` bijectively

`θ_i` (GKS 1990, after (5.3); article §2, `Crank/K125/Theta.lean` in the other project) on the coordinates
`c₁, …, c₄` of `C4` (`c₀ = −Σ`). We add the explicit inverse (denominator 5) and prove that `θ_i` is a bijection from
the vectors of size `m` onto the vectors of size `5m + 4` with crank `≡ 3i`, hence (through `Abacus.coresOfSize`) from
the 5-cores of `m` onto the 5-cores of `5m + 4` of crank `3i` (`thetaCores`): step 1 of Proposition `prop:AB`. -/
namespace Pi

def crankC (c : C4) : ℤ := 4 * (-(c.c1 + c.c2 + c.c3 + c.c4)) + c.c1 + c.c3 + 4 * c.c4

def thetaC : Fin 5 → C4 → C4
  | 0, m => ⟨-m.c1 - m.c2 + m.c3 + m.c4 + 1, 2 * m.c1 + m.c2 + 2 * m.c3, -2 * m.c2 - 2 * m.c3 - m.c4 - 1,
      -2 * m.c1 - m.c3 - 2 * m.c4 - 1⟩
  | 1, m => ⟨-m.c2 - 2 * m.c3 - 2 * m.c4 - 1, -2 * m.c1 - 2 * m.c2 - m.c4, m.c1 + 2 * m.c2 + 2 * m.c3,
      -m.c1 + m.c2 - m.c3 + m.c4⟩
  | 2, m => ⟨2 * m.c2 + 2 * m.c3 + m.c4 + 1, -m.c1 - 2 * m.c3 - 2 * m.c4 - 1, -2 * m.c1 - 2 * m.c2 - m.c3,
      2 * m.c1 + m.c2 + 2 * m.c4⟩
  | 3, m => ⟨-m.c1 - 2 * m.c2 - 2 * m.c3, 2 * m.c2 + m.c3 + 2 * m.c4 + 1, m.c1 + m.c2 - m.c3 - m.c4 - 1,
      2 * m.c1 + 2 * m.c3 + m.c4⟩
  | 4, m => ⟨2 * m.c1 + 2 * m.c2 + m.c3, m.c1 - m.c2 - m.c3 + m.c4, m.c2 + 2 * m.c3 + 2 * m.c4 + 1,
      -m.c1 - 2 * m.c2 - 2 * m.c4 - 1⟩

/-- The `0`-th coordinate of `θ_i` in the article is `−Σ` of these four. -/
def thetaC0 : Fin 5 → C4 → ℤ
  | 0, m => m.c1 + 2 * m.c2 + 2 * m.c4 + 1
  | 1, m => 2 * m.c1 + m.c3 + 2 * m.c4 + 1
  | 2, m => m.c1 - m.c2 + m.c3 - m.c4
  | 3, m => -2 * m.c1 - m.c2 - 2 * m.c4
  | 4, m => -2 * m.c1 - 2 * m.c3 - m.c4

def thetaInv : Fin 5 → C4 → C4
  | 0, n => ⟨(-n.c1 + n.c2 + n.c3 - n.c4 + 1) / 5, (-2 * n.c1 - n.c2 - 2 * n.c3) / 5,
      (2 * n.c1 + 2 * n.c2 + n.c4 - 1) / 5, (-2 * n.c2 - n.c3 - 2 * n.c4 - 3) / 5⟩
  | 1, n => ⟨(-2 * n.c2 - n.c3 - 2 * n.c4) / 5, (n.c1 + 2 * n.c3 + 2 * n.c4 + 1) / 5,
      (-n.c1 + n.c2 + n.c3 - n.c4 - 1) / 5, (-2 * n.c1 - n.c2 - 2 * n.c3 - 2) / 5⟩
  | 2, n => ⟨(-2 * n.c1 - n.c2 - 2 * n.c3 + 1) / 5, (2 * n.c1 + 2 * n.c2 + n.c4) / 5,
      (-2 * n.c2 - n.c3 - 2 * n.c4 - 2) / 5, (n.c1 + 2 * n.c3 + 2 * n.c4 - 1) / 5⟩
  | 3, n => ⟨(n.c1 + 2 * n.c3 + 2 * n.c4 + 2) / 5, (-n.c1 + n.c2 + n.c3 - n.c4) / 5,
      (-2 * n.c1 - n.c2 - 2 * n.c3 - 1) / 5, (2 * n.c1 + 2 * n.c2 + n.c4 - 2) / 5⟩
  | 4, n => ⟨(2 * n.c1 + 2 * n.c2 + n.c4 + 1) / 5, (-2 * n.c2 - n.c3 - 2 * n.c4 - 1) / 5,
      (n.c1 + 2 * n.c3 + 2 * n.c4) / 5, (-n.c1 + n.c2 + n.c3 - n.c4 - 2) / 5⟩

theorem thetaC0_eq (i : Fin 5) (m : C4) :
    thetaC0 i m = -((thetaC i m).c1 + (thetaC i m).c2 + (thetaC i m).c3 + (thetaC i m).c4) := by
  fin_cases i <;> simp [thetaC0, thetaC] <;> ring

theorem size2_thetaC (i : Fin 5) (m : C4) : size2 (thetaC i m) = 5 * size2 m + 8 := by
  fin_cases i <;> simp [thetaC, size2] <;> ring

theorem crank_thetaC (i : Fin 5) (m : C4) : (crankC (thetaC i m) - 3 * (i : ℤ)) % 5 = 0 := by
  fin_cases i <;> simp [thetaC, crankC] <;> omega

theorem thetaC_inj (i : Fin 5) {m m' : C4} (h : thetaC i m = thetaC i m') : m = m' := by
  obtain ⟨a1, a2, a3, a4⟩ := m
  obtain ⟨b1, b2, b3, b4⟩ := m'
  fin_cases i <;> simp [thetaC, C4.mk.injEq] at h ⊢ <;> omega

theorem thetaInv_thetaC (i : Fin 5) (m : C4) : thetaInv i (thetaC i m) = m := by
  obtain ⟨a1, a2, a3, a4⟩ := m
  fin_cases i <;> simp [thetaC, thetaInv, C4.mk.injEq] <;> omega

theorem thetaC_thetaInv (i : Fin 5) {n : C4} (hc : (crankC n - 3 * (i : ℤ)) % 5 = 0) (hl : (lin n - 4) % 5 = 0) :
    thetaC i (thetaInv i n) = n := by
  obtain ⟨a1, a2, a3, a4⟩ := n
  fin_cases i <;> simp [thetaC, thetaInv, C4.mk.injEq, crankC, lin] at hc hl ⊢ <;> omega

lemma lin_of_size2 {n : C4} {m : ℤ} (h : size2 n = 2 * (5 * m + 4)) : (lin n - 4) % 5 = 0 := by
  have e : size2 n = 5 * ((n.c1 + n.c2 + n.c3 + n.c4) ^ 2 + n.c1 ^ 2 + n.c2 ^ 2 + n.c3 ^ 2 + n.c4 ^ 2) + 2 * lin n := by
    simp only [size2, lin]
  generalize ((n.c1 + n.c2 + n.c3 + n.c4) ^ 2 + n.c1 ^ 2 + n.c2 ^ 2 + n.c3 ^ 2 + n.c4 ^ 2) = q at e
  omega

open Finset in
/-- All vectors `c` with `4 size2 c + 8 = N` (that is `8(|κ| + 1) = N`). -/
def vecs (N : ℤ) : Finset C4 := (range 5).biUnion (fun r => coreSet N r)

open Finset in
lemma mem_vecs {N : ℤ} {c : C4} : c ∈ vecs N ↔ 4 * size2 c + 8 = N := by
  rw [vecs, mem_biUnion]
  constructor
  · rintro ⟨r, -, hr⟩; exact (mem_coreSet.1 hr).1
  · intro h
    refine ⟨(lin c % 5).toNat, mem_range.2 (by omega), mem_coreSet.2 ⟨h, ?_⟩⟩
    omega

open Finset in
/-- **`a₅(5m + 4) = 5 a₅(m)`** on the charge vectors (hence on the 5-cores, by `Abacus.coresOfSize`): the vectors of
size `5m + 4` split into the five crank classes, each in bijection with the vectors of size `m` through `θ_i`. -/
theorem card_vecs_5m4 (m : ℤ) : (vecs (8 * (5 * m + 4) + 8)).card = 5 * (vecs (8 * m + 8)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun c => ((2 * crankC c) % 5).toNat) (t := range 5)
    (fun c _ => mem_coe.2 (mem_range.2 (show ((2 * crankC c) % 5).toNat < 5 by omega)))]
  have hfib : ∀ i ∈ range 5, ((vecs (8 * (5 * m + 4) + 8)).filter (fun c => ((2 * crankC c) % 5).toNat = i)).card =
      (vecs (8 * m + 8)).card := by
    intro i hi
    rw [mem_range] at hi
    have hci : ∀ c : C4, ((2 * crankC c) % 5).toNat = i ↔ (crankC c - 3 * ((⟨i, hi⟩ : Fin 5) : ℤ)) % 5 = 0 := by
      intro c; simp only; omega
    symm
    apply card_nbij' (thetaC ⟨i, hi⟩) (thetaInv ⟨i, hi⟩)
    · intro c hc
      rw [mem_coe, mem_vecs] at hc
      rw [mem_coe, mem_filter, mem_vecs, size2_thetaC, hci]
      exact ⟨by linarith, crank_thetaC _ _⟩
    · intro c hc
      rw [mem_coe, mem_filter, mem_vecs, hci] at hc
      have hl := lin_of_size2 (n := c) (m := m) (by linarith [hc.1])
      have ht := size2_thetaC ⟨i, hi⟩ (thetaInv ⟨i, hi⟩ c)
      rw [thetaC_thetaInv _ hc.2 (by omega)] at ht
      rw [mem_coe, mem_vecs]
      linarith [hc.1]
    · intro c _; exact thetaInv_thetaC _ c
    · intro c hc
      rw [mem_coe, mem_filter, mem_vecs, hci] at hc
      have hl := lin_of_size2 (n := c) (m := m) (by linarith [hc.1])
      exact thetaC_thetaInv _ hc.2 (by omega)
  rw [sum_congr rfl hfib, sum_const, card_range, smul_eq_mul]

end Pi

namespace Abacus

open Pi

/-- **Step 1 of `prop:AB`**: `θ_i` is a bijection from the 5-cores of `m` onto the 5-cores of `5m + 4` whose GKS
crank is `≡ 3i (mod 5)`; in particular `a₅(5m + 4) = 5 a₅(m)`, and `γ = θ_i⁻¹` on the cores of crank `3i`. -/
noncomputable def thetaCores (i : Fin 5) (m : ℕ) :
    {κ : YoungDiagram // IsCore 5 κ ∧ κ.card = m} ≃
      {κ : YoungDiagram // IsCore 5 κ ∧ κ.card = 5 * m + 4 ∧ (crankC (Phi κ) - 3 * (i : ℤ)) % 5 = 0} where
  toFun κ := ⟨(coreEquiv.symm (thetaC i (Phi κ.1))).1, (coreEquiv.symm _).2, by
      have h := coreEquiv_size2 (coreEquiv.symm (thetaC i (Phi κ.1)))
      rw [Equiv.apply_symm_apply, size2_thetaC, size2_Phi κ.2.1, κ.2.2] at h
      omega, by rw [Phi_symm]; exact crank_thetaC i _⟩
  invFun κ := ⟨(coreEquiv.symm (thetaInv i (Phi κ.1))).1, (coreEquiv.symm _).2, by
      have h := coreEquiv_size2 (coreEquiv.symm (thetaInv i (Phi κ.1)))
      rw [Equiv.apply_symm_apply] at h
      have hs := size2_Phi κ.2.1
      rw [κ.2.2.1] at hs
      have hl := lin_of_size2 (m := m) (by rw [hs]; push_cast; ring)
      have ht := size2_thetaC i (thetaInv i (Phi κ.1))
      rw [thetaC_thetaInv i κ.2.2.2 hl, hs] at ht
      push_cast at ht
      omega⟩
  left_inv κ := by
    apply Subtype.ext
    simp only
    rw [Phi_symm, thetaInv_thetaC]
    have : coreEquiv.symm (Phi κ.1) = ⟨κ.1, κ.2.1⟩ := coreEquiv.symm_apply_eq.2 rfl
    rw [this]
  right_inv κ := by
    apply Subtype.ext
    simp only
    have hs := size2_Phi κ.2.1
    rw [κ.2.2.1] at hs
    have hl := lin_of_size2 (m := m) (by rw [hs]; push_cast; ring)
    rw [Phi_symm, thetaC_thetaInv i κ.2.2.2 hl]
    have : coreEquiv.symm (Phi κ.1) = ⟨κ.1, κ.2.1⟩ := coreEquiv.symm_apply_eq.2 rfl
    rw [this]

end Abacus
