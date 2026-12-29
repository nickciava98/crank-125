import Mathlib
/-! # Certificati di assenza: il principio di valutazione

Una distribuzione modulo `T` è una funzione `c : Fin T → ℤ` (il numero di oggetti in ogni classe). È
*equidistribuita* se è costante. Se lo è, la sua valutazione `∑ r, c r * g ^ r` in un elemento `g` di un anello
commutativo con `g ^ T = 1` e `g - 1` invertibile è zero (somma geometrica). Quindi una valutazione non nulla,
calcolata per esempio in `ZMod P`, certifica che la distribuzione non è equidistribuita. -/
namespace Crank.K125

def Equi {T : ℕ} (c : Fin T → ℤ) : Prop := ∀ r s, c r = c s

def ev {T : ℕ} {R : Type*} [CommRing R] (c : Fin T → ℤ) (g : R) : R :=
  ∑ r : Fin T, (c r : R) * g ^ (r : ℕ)

theorem ev_eq_zero {T : ℕ} {R : Type*} [CommRing R] (c : Fin T → ℤ) (g : R)
    (hg : g ^ T = 1) (hu : IsUnit (g - 1)) (h : Equi c) : ev c g = 0 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [ev]
  have hc : ∀ r : Fin T, c r = c ⟨0, hT⟩ := fun r => h r _
  have hs : (∑ i ∈ Finset.range T, g ^ i) = 0 := by
    have := geom_sum_mul g T
    rw [hg, sub_self] at this
    exact (hu.mul_left_eq_zero).mp this
  unfold ev
  simp_rw [hc, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => g ^ i) T, hs, mul_zero]

/-- La forma usata nei certificati: valutazione non nulla ⇒ non equidistribuita. -/
theorem not_equi_of_ev {T : ℕ} {R : Type*} [CommRing R] (c : Fin T → ℤ) (g : R)
    (hg : g ^ T = 1) (hu : IsUnit (g - 1)) (h : ev c g ≠ 0) : ¬ Equi c :=
  fun he => h (ev_eq_zero c g hg hu he)

end Crank.K125
