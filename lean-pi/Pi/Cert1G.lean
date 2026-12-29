import Pi.Reduce
import PiFast.Data
/-! # Theorem Π, identity r = 1, G: the certificate passes (`native_decide`) -/
namespace Pi

theorem cert1G : certOK 1 false rels1G = true := by
  native_decide

/-- `θ_N(φ_L) = ε θ_N(φ_R)` for every `N` (r = 1, G). -/
theorem pi1G (N : ℤ) :
    theta N (phiL 1 (classes 1 false).1 (classes 1 false).2.1) = (classes 1 false).2.2 * theta N (phiR 1 false) :=
  theta_phiL_eq 1 false rels1G cert1G N

end Pi
