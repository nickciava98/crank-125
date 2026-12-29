import Pi.Reduce
import PiFast.Data
/-! # Theorem Π, identity r = 2, G: the certificate passes (`native_decide`) -/
namespace Pi

theorem cert2G : certOK 2 false rels2G = true := by
  native_decide

/-- `θ_N(φ_L) = ε θ_N(φ_R)` for every `N` (r = 2, G). -/
theorem pi2G (N : ℤ) :
    theta N (phiL 2 (classes 2 false).1 (classes 2 false).2.1) = (classes 2 false).2.2 * theta N (phiR 2 false) :=
  theta_phiL_eq 2 false rels2G cert2G N

end Pi
