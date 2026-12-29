import Mathlib
import Pi.Theta5
import Pi.Garvan2
/-! # Garvan 2001, Theorem 3.3, in the form used by Proposition `prop:AB`, Step 4

On the 5-cores of `25m + 24` the cell of Garvan's crank for `5 ∣ w` is `(crank κ, n₂)` (`Abacus.garvanCell_of_dvd`).
Writing `κ = θ_i(κ')`, `κ' = θ_j(κ'')` (`|κ'| = 5m + 4`, `|κ''| = m`):
* `c2_thetaC`: `n₂(θ_i κ') ≡ crank κ' + e_i (mod 5)` with `e = (0, 4, 2, 3, 1)` (on the class `lin ≡ 4` of size `5m + 4`);
* `card_cell_ij`: the cores of `25m + 24` with `crank ≡ 3i` and `n₂ ≡ 3j + e_i` are `θ_i θ_j` of the cores of `m`
  (`γ²` is the inverse), so each of the 25 cells has `a₅(m)` elements (`card_cell`, any `(u, v)`);
* `card_garvanCell_cores`: the same on 5-cores (`YoungDiagram`s), with the cell of `Abacus.garvanCell`. -/
namespace Pi

open Finset

def eG : Fin 5 → ℤ
  | 0 => 0
  | 1 => 4
  | 2 => 2
  | 3 => 3
  | 4 => 1

theorem c2_thetaC (i : Fin 5) {c : C4} (hl : (lin c - 4) % 5 = 0) :
    ((thetaC i c).c2 - crankC c - eG i) % 5 = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := c
  fin_cases i <;> simp [thetaC, crankC, lin, eG] at hl ⊢ <;> omega

lemma lin_thetaC (j : Fin 5) (c : C4) : (lin (thetaC j c) - 4) % 5 = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := c
  fin_cases j <;> simp [thetaC, lin] <;> omega

/-- The cell `(crank ≡ 3i, n₂ ≡ 3j + e_i)` of the vectors of `25m + 24` is `θ_i θ_j` of the vectors of `m`. -/
theorem card_cell_ij (m : ℤ) (i j : Fin 5) :
    ((vecs (8 * (25 * m + 24) + 8)).filter
      (fun c => (crankC c - 3 * (i : ℤ)) % 5 = 0 ∧ (c.c2 - 3 * (j : ℤ) - eG i) % 5 = 0)).card =
      (vecs (8 * m + 8)).card := by
  symm
  apply card_nbij' (fun c => thetaC i (thetaC j c)) (fun c => thetaInv j (thetaInv i c))
  · intro c hc
    rw [mem_coe, mem_vecs] at hc
    beta_reduce
    rw [mem_coe, mem_filter, mem_vecs, size2_thetaC, size2_thetaC]
    refine ⟨by linarith, crank_thetaC i _, ?_⟩
    have h1 := c2_thetaC i (lin_thetaC j c)
    have h2 := crank_thetaC j c
    omega
  · intro c hc
    rw [mem_coe, mem_filter, mem_vecs] at hc
    obtain ⟨hs, hci, hcj⟩ := hc
    have hl := lin_of_size2 (n := c) (m := 5 * m + 4) (by linarith)
    have hc' := thetaC_thetaInv i hci hl
    set c' := thetaInv i c
    have hs' : size2 c' = 2 * (5 * m + 4) := by
      have := size2_thetaC i c'; rw [hc'] at this; linarith
    have hl' := lin_of_size2 hs'
    have h1 := c2_thetaC i hl'
    rw [hc'] at h1
    have hcj' : (crankC c' - 3 * (j : ℤ)) % 5 = 0 := by omega
    have hl'' : (lin c' - 4) % 5 = 0 := hl'
    have hc'' := thetaC_thetaInv j hcj' (by
      have : size2 c' = 2 * (5 * m + 4) := hs'
      exact lin_of_size2 this)
    have hs'' : size2 (thetaInv j c') = 2 * m := by
      have := size2_thetaC j (thetaInv j c'); rw [hc''] at this; linarith
    rw [mem_coe, mem_vecs]
    linarith
  · intro c _
    simp only [thetaInv_thetaC]
  · intro c hc
    rw [mem_coe, mem_filter, mem_vecs] at hc
    obtain ⟨hs, hci, hcj⟩ := hc
    have hl := lin_of_size2 (n := c) (m := 5 * m + 4) (by linarith)
    have hc' := thetaC_thetaInv i hci hl
    set c' := thetaInv i c
    have hs' : size2 c' = 2 * (5 * m + 4) := by
      have := size2_thetaC i c'; rw [hc'] at this; linarith
    have hl' := lin_of_size2 hs'
    have h1 := c2_thetaC i hl'
    rw [hc'] at h1
    have hcj' : (crankC c' - 3 * (j : ℤ)) % 5 = 0 := by omega
    simp only
    rw [thetaC_thetaInv j hcj' hl', hc']

/-- **Garvan's Theorem 3.3** (the form used here): on the vectors of `25m + 24`, each of the 25 classes of
`(crank, n₂) mod 5` has as many elements as the vectors of `m`. -/
theorem card_cell (m u v : ℤ) :
    ((vecs (8 * (25 * m + 24) + 8)).filter (fun c => (crankC c - u) % 5 = 0 ∧ (c.c2 - v) % 5 = 0)).card =
      (vecs (8 * m + 8)).card := by
  set i : Fin 5 := ⟨((2 * u) % 5).toNat, by omega⟩ with hi
  set j : Fin 5 := ⟨((2 * (v - eG i)) % 5).toNat, by omega⟩ with hj
  rw [← card_cell_ij m i j]
  congr 1
  apply filter_congr
  intro c _
  have hiv : ((i : ℕ) : ℤ) = (2 * u) % 5 := by rw [hi]; simp only; omega
  have hjv : ((j : ℕ) : ℤ) = (2 * (v - eG i)) % 5 := by rw [hj]; simp only; omega
  rw [hiv, hjv]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> omega
  · rintro ⟨h1, h2⟩; constructor <;> omega

end Pi

namespace Abacus

open Finset Pi

theorem core_of_isCore {μ : YoungDiagram} (h : IsCore 5 μ) : core μ = μ :=
  Phi_injective (isCore_core μ) h (Phi_core μ)

/-- The 5-cores of size `n`, as a `Finset`. -/
noncomputable def coresOf (n : ℕ) : Finset YoungDiagram :=
  (vecs (8 * n + 8)).image (fun c => (coreEquiv.symm c).1)

theorem mem_coresOf {n : ℕ} {κ : YoungDiagram} : κ ∈ coresOf n ↔ IsCore 5 κ ∧ κ.card = n := by
  rw [coresOf, mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [mem_vecs] at hc
    have hs := coreEquiv_size2 (coreEquiv.symm c)
    rw [Equiv.apply_symm_apply] at hs
    refine ⟨(coreEquiv.symm c).2, by omega⟩
  · rintro ⟨hκ, hn⟩
    refine ⟨Phi κ, mem_vecs.2 (by rw [size2_Phi hκ, hn]; ring), ?_⟩
    have : coreEquiv.symm (Phi κ) = ⟨κ, hκ⟩ := coreEquiv.symm_apply_eq.2 rfl
    rw [this]

lemma inj_symm : Set.InjOn (fun c => (coreEquiv.symm c).1) (Set.univ : Set C4) := fun c _ c' _ h => by
  have := congrArg Phi h
  simp only at this
  rwa [Phi_symm, Phi_symm] at this

theorem card_coresOf (n : ℕ) : (coresOf n).card = (vecs (8 * n + 8)).card :=
  card_image_of_injOn (fun c _ c' _ h => inj_symm (Set.mem_univ c) (Set.mem_univ c') h)

/-- **Garvan's Theorem 3.3 on 5-cores, through `garvanCell`**: for every cell `(u, v)` the 5-cores of `25m + 24`
with Garvan cell `(u, v)` are as many as the 5-cores of `m` (for a core `w = 0`, so `5 ∣ w`). -/
theorem card_garvanCell_cores (m : ℕ) (u v : ZMod 5) :
    ((coresOf (25 * m + 24)).filter (fun κ => garvanCell κ = (u, v))).card = (coresOf m).card := by
  rw [card_coresOf, coresOf, filter_image, card_image_of_injOn
    (fun c _ c' _ h => inj_symm (Set.mem_univ c) (Set.mem_univ c') h)]
  have hcell : ∀ c : C4, garvanCell (coreEquiv.symm c).1 = (u, v) ↔
      (crankC c - u.val) % 5 = 0 ∧ (c.c2 - v.val) % 5 = 0 := by
    intro c
    have hcore := (coreEquiv.symm c).2
    have hw : (5 : ℤ) ∣ ∑ a : Fin 5, ((quot (coreEquiv.symm c).1 a).card : ℤ) := by
      have h := card_eq_core_add_quot (coreEquiv.symm c).1
      rw [core_of_isCore hcore] at h
      have h0 : ∑ a : Fin 5, (quot (coreEquiv.symm c).1 a).card = 0 := by omega
      rw [show ∑ a : Fin 5, ((quot (coreEquiv.symm c).1 a).card : ℤ) =
        ((∑ a : Fin 5, (quot (coreEquiv.symm c).1 a).card : ℕ) : ℤ) by push_cast; rfl, h0]
      simp
    have hu : (((u.val : ℕ) : ℤ) : ZMod 5) = u := by simp
    have hv : (((v.val : ℕ) : ℤ) : ZMod 5) = v := by simp
    rw [garvanCell_of_dvd hw, core_of_isCore hcore, Phi_symm, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have e1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h1.trans hu.symm)
      have e2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h2.trans hv.symm)
      push_cast at e1 e2
      constructor <;> omega
    · rintro ⟨h1, h2⟩
      constructor
      · rw [← hu, ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; omega
      · rw [← hv, ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; omega
  rw [filter_congr (fun c _ => hcell c)]
  have := card_cell (m : ℤ) u.val v.val
  push_cast at this ⊢
  exact this

end Abacus
