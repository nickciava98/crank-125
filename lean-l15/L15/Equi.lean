import Mathlib
/-! # L15: equidistribution mod 125, its invariances and the evaluation principle -/
namespace L15
open Finset

/-- `f` is equidistributed mod 125 on `P`: each residue class has `|P|/125` elements. -/
def Equi (f : List ℕ → ℤ) (P : Finset (List ℕ)) : Prop :=
  ∀ r ∈ range 125, 125 * (P.filter (fun x => f x % 125 = r)).card = P.card

theorem emod_eq_iff_cast (z : ℤ) (r : ℕ) (hr : r < 125) :
    z % 125 = r ↔ (z : ZMod 125) = ((r : ℤ) : ZMod 125) := by
  have hr' : (r : ℤ) % 125 = r := Int.emod_eq_of_lt (by omega) (by omega)
  rw [ZMod.intCast_eq_intCast_iff']
  simp only [Nat.cast_ofNat, hr']

theorem equi_iff (f : List ℕ → ℤ) (P : Finset (List ℕ)) :
    Equi f P ↔ ∀ ρ : ZMod 125, 125 * (P.filter (fun x => (f x : ZMod 125) = ρ)).card = P.card := by
  constructor
  · intro h ρ
    have hv := ZMod.val_lt ρ
    have := h ρ.val (mem_range.mpr hv)
    rwa [show (P.filter (fun x => f x % 125 = (ρ.val : ℤ))) = P.filter (fun x => (f x : ZMod 125) = ρ) by
      apply filter_congr; intro x _
      rw [emod_eq_iff_cast _ _ hv]; simp] at this
  · intro h r hr
    have hr' := mem_range.mp hr
    have := h ((r : ℤ) : ZMod 125)
    rwa [show (P.filter (fun x => (f x : ZMod 125) = ((r : ℤ) : ZMod 125))) =
        P.filter (fun x => f x % 125 = r) by
      apply filter_congr; intro x _; rw [emod_eq_iff_cast _ _ hr']] at this

/-- Multiplying by a unit mod 125 and adding a constant keeps equidistribution. -/
theorem equi_unit (f : List ℕ → ℤ) (P : Finset (List ℕ)) (v k : ℤ) (hv : IsUnit (v : ZMod 125)) :
    Equi f P → Equi (fun x => v * f x + k) P := by
  rw [equi_iff, equi_iff]
  intro h ρ
  obtain ⟨u, hu⟩ := hv
  have := h (u⁻¹ * (ρ - k))
  rw [← this]
  congr 2
  apply filter_congr
  intro x _
  push_cast
  rw [← hu]
  constructor
  · intro e; rw [← e]; simp [← mul_assoc]
  · intro e; rw [e, ← mul_assoc, Units.mul_inv, one_mul]; ring

/-- **Evaluation principle.** If `f` is equidistributed mod 125 on `P` and the 125 values `g^(m·r mod 125)` sum
to `0` mod `Q`, then so does `Σ_{x ∈ P} g^(m·f(x) mod 125)`. -/
theorem eval_zero (f : List ℕ → ℤ) (P : Finset (List ℕ)) (g m Q : ℕ)
    (hsum : (∑ r ∈ range 125, g ^ ((m * r) % 125)) % Q = 0) (h : Equi f P) :
    (∑ x ∈ P, g ^ (((m : ℤ) * f x) % 125).toNat) % Q = 0 := by
  have hmaps : ∀ x ∈ P, (f x % 125).toNat ∈ range 125 := by
    intro x _; rw [mem_range]; omega
  have hexp : ∀ x, (((m : ℤ) * f x) % 125).toNat = (m * (f x % 125).toNat) % 125 := by
    intro x
    have h0 : 0 ≤ f x % 125 := Int.emod_nonneg _ (by norm_num)
    have key : ((m : ℤ) * f x) % 125 = (((m * (f x % 125).toNat) % 125 : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg h0]
      conv_rhs => rw [Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.mul_emod]
    rw [key, Int.toNat_natCast]
  simp_rw [hexp]
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hcard : ∀ r ∈ range 125, (P.filter (fun x => (f x % 125).toNat = r)).card * 125 = P.card := by
    intro r hr
    have := h r hr
    rw [show P.filter (fun x => (f x % 125).toNat = r) = P.filter (fun x => f x % 125 = r) by
      apply filter_congr; intro x _; omega]
    linarith
  have : ∀ r ∈ range 125, ∑ x ∈ P with (f x % 125).toNat = r, g ^ (m * (f x % 125).toNat % 125) =
      (P.card / 125) * g ^ (m * r % 125) := by
    intro r hr
    have e1 : ∑ x ∈ P with (f x % 125).toNat = r, g ^ (m * (f x % 125).toNat % 125) =
        ∑ x ∈ P with (f x % 125).toNat = r, g ^ (m * r % 125) :=
      sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
    rw [e1, sum_const, smul_eq_mul]
    have := hcard r hr
    rw [show P.card / 125 = (P.filter (fun x => (f x % 125).toNat = r)).card by omega]
  rw [sum_congr rfl this, ← mul_sum, Nat.mul_mod, hsum, mul_zero, Nat.zero_mod]

end L15
