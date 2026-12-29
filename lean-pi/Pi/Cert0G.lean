import Pi.Reduce
import PiFast.Data
/-! # Theorem Π, identity r = 0, G: the certificate passes (`native_decide`) -/
namespace Pi

theorem cert0G : certOK 0 false rels0G = true := by
  native_decide

/-- `θ_N(φ_L) = ε θ_N(φ_R)` for every `N` (r = 0, G). -/
theorem pi0G (N : ℤ) :
    theta N (phiL 0 (classes 0 false).1 (classes 0 false).2.1) = (classes 0 false).2.2 * theta N (phiR 0 false) :=
  theta_phiL_eq 0 false rels0G cert0G N

end Pi
