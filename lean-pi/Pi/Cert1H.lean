import Pi.Reduce
import PiFast.Data
/-! # Theorem Π, identity r = 1, H: the certificate passes (`native_decide`) -/
namespace Pi

theorem cert1H : certOK 1 true rels1H = true := by
  native_decide

/-- `θ_N(φ_L) = ε θ_N(φ_R)` for every `N` (r = 1, H). -/
theorem pi1H (N : ℤ) :
    theta N (phiL 1 (classes 1 true).1 (classes 1 true).2.1) = (classes 1 true).2.2 * theta N (phiR 1 true) :=
  theta_phiL_eq 1 true rels1H cert1H N

end Pi
