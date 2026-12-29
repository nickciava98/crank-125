import Pi.Reduce
import PiFast.Data
/-! # Theorem Π, identity r = 3, H: the certificate passes (`native_decide`) -/
namespace Pi

theorem cert3H : certOK 3 true rels3H = true := by
  native_decide

/-- `θ_N(φ_L) = ε θ_N(φ_R)` for every `N` (r = 3, H). -/
theorem pi3H (N : ℤ) :
    theta N (phiL 3 (classes 3 true).1 (classes 3 true).2.1) = (classes 3 true).2.2 * theta N (phiR 3 true) :=
  theta_phiL_eq 3 true rels3H cert3H N

end Pi
