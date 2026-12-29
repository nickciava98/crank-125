import Crank.K125.Series
/-! # K125: nessuna forma prodotto `F_e` è equidistribuita mod 125 su `n = 124`

Per ogni `e ∈ {-3..3}^7` con `∑ e_j = 1` (59 710 vettori), `D_e = [q^124] F_e(z,q)` in `ℤ[ℤ/125]`
non è equidistribuita: la sua valutazione in `g` (ordine 25 in `ZMod P`) non è nulla. -/
namespace Crank.K125.Prod
open Crank.K125

theorem check_true : check = true := by native_decide

theorem prod_cert :
    ∀ e ∈ Theta, ¬ Equi (fun r : Fin 125 => (Dist e).coeff ((r : ℕ) : ZMod 125)) := by
  intro e he
  apply not_equi_of_ev _ g g_pow g_unit
  rw [← phi_eval, phi_Dist, ← FserT_eq]
  exact ne_zero_of_check check_true e he

end Crank.K125.Prod
