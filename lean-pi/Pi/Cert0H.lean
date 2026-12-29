import Pi.Reduce
import PiFast.Data
/-! # Theorem Π, identity r = 0, H: the certificate passes (`native_decide`) -/
namespace Pi

theorem cert0H : certOK 0 true rels0H = true := by
  native_decide

/-- `θ_N(φ_L) = ε θ_N(φ_R)` for every `N` (r = 0, H). -/
theorem pi0H (N : ℤ) :
    theta N (phiL 0 (classes 0 true).1 (classes 0 true).2.1) = (classes 0 true).2.2 * theta N (phiR 0 true) :=
  theta_phiL_eq 0 true rels0H cert0H N

end Pi
