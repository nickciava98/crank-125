import Pi.Reduce
import PiFast.Data
/-! # Theorem Π, identity r = 2, H: the certificate passes (`native_decide`) -/
namespace Pi

theorem cert2H : certOK 2 true rels2H = true := by
  native_decide

/-- `θ_N(φ_L) = ε θ_N(φ_R)` for every `N` (r = 2, H). -/
theorem pi2H (N : ℤ) :
    theta N (phiL 2 (classes 2 true).1 (classes 2 true).2.1) = (classes 2 true).2.2 * theta N (phiR 2 true) :=
  theta_phiL_eq 2 true rels2H cert2H N

end Pi
