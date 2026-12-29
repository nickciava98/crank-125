import Pi.Reduce
import PiFast.Data
/-! # Theorem Π, identity r = 3, G: the certificate passes (`native_decide`) -/
namespace Pi

theorem cert3G : certOK 3 false rels3G = true := by
  native_decide

/-- `θ_N(φ_L) = ε θ_N(φ_R)` for every `N` (r = 3, G). -/
theorem pi3G (N : ℤ) :
    theta N (phiL 3 (classes 3 false).1 (classes 3 false).2.1) = (classes 3 false).2.2 * theta N (phiR 3 false) :=
  theta_phiL_eq 3 false rels3G cert3G N

end Pi
