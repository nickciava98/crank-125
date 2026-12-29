import Pi.Cert0H
import Pi.Cert0G
import Pi.Cert1H
import Pi.Cert1G
import Pi.Cert2H
import Pi.Cert2G
import Pi.Cert3H
import Pi.Cert3G
/-! # Theorem Π, lattice part: the eight identities `θ_N(φ_L) = ε θ_N(φ_R)` for every `N` -/
namespace Pi

theorem pi_all (N : ℤ) :
    (theta N (phiL 0 (classes 0 true).1 (classes 0 true).2.1) = (classes 0 true).2.2 * theta N (phiR 0 true)) ∧
    (theta N (phiL 0 (classes 0 false).1 (classes 0 false).2.1) = (classes 0 false).2.2 * theta N (phiR 0 false)) ∧
    (theta N (phiL 1 (classes 1 true).1 (classes 1 true).2.1) = (classes 1 true).2.2 * theta N (phiR 1 true)) ∧
    (theta N (phiL 1 (classes 1 false).1 (classes 1 false).2.1) = (classes 1 false).2.2 * theta N (phiR 1 false)) ∧
    (theta N (phiL 2 (classes 2 true).1 (classes 2 true).2.1) = (classes 2 true).2.2 * theta N (phiR 2 true)) ∧
    (theta N (phiL 2 (classes 2 false).1 (classes 2 false).2.1) = (classes 2 false).2.2 * theta N (phiR 2 false)) ∧
    (theta N (phiL 3 (classes 3 true).1 (classes 3 true).2.1) = (classes 3 true).2.2 * theta N (phiR 3 true)) ∧
    (theta N (phiL 3 (classes 3 false).1 (classes 3 false).2.1) = (classes 3 false).2.2 * theta N (phiR 3 false)) :=
  ⟨pi0H N, pi0G N, pi1H N, pi1G N, pi2H N, pi2G N, pi3H N, pi3G N⟩

end Pi
