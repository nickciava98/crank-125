import Pi.Main
import Pi.Delta
/-! # Theorem Π on the 5-cores: signed counts of cores = theta coefficients of the product side

For `r = 0…3` and the two kinds `H`, `G`: the number of 5-cores with `8(|κ| + 1) = N`, `Σ i cᵢ ≡ r (mod 5)` and
`Q(c) ≡ pa`, minus those with `Q(c) ≡ na`, is `ε` times the `N`-th coefficient of the theta series of `phiR`
(a product of four one-dimensional theta series, i.e. the eta quotients `P_H`, `P_G` by the triple product). -/
namespace Pi

theorem cores_eq_phiR (r : ℕ) (isH : Bool) (rels : List (V × ℤ)) (h : certOK r isH rels = true) (N : ℤ) :
    ∑ m ∈ coreSet N r, wt (classes r isH).1 (classes r isH).2.1 (quad m) =
      (classes r isH).2.2 * theta N (phiR r isH) := by
  rw [cores_eq_theta]
  exact theta_phiL_eq r isH rels h N

theorem pi_cores (N : ℤ) :
    (∑ m ∈ coreSet N 0, wt (classes 0 true).1 (classes 0 true).2.1 (quad m) = (classes 0 true).2.2 * theta N (phiR 0 true)) ∧
    (∑ m ∈ coreSet N 0, wt (classes 0 false).1 (classes 0 false).2.1 (quad m) = (classes 0 false).2.2 * theta N (phiR 0 false)) ∧
    (∑ m ∈ coreSet N 1, wt (classes 1 true).1 (classes 1 true).2.1 (quad m) = (classes 1 true).2.2 * theta N (phiR 1 true)) ∧
    (∑ m ∈ coreSet N 1, wt (classes 1 false).1 (classes 1 false).2.1 (quad m) = (classes 1 false).2.2 * theta N (phiR 1 false)) ∧
    (∑ m ∈ coreSet N 2, wt (classes 2 true).1 (classes 2 true).2.1 (quad m) = (classes 2 true).2.2 * theta N (phiR 2 true)) ∧
    (∑ m ∈ coreSet N 2, wt (classes 2 false).1 (classes 2 false).2.1 (quad m) = (classes 2 false).2.2 * theta N (phiR 2 false)) ∧
    (∑ m ∈ coreSet N 3, wt (classes 3 true).1 (classes 3 true).2.1 (quad m) = (classes 3 true).2.2 * theta N (phiR 3 true)) ∧
    (∑ m ∈ coreSet N 3, wt (classes 3 false).1 (classes 3 false).2.1 (quad m) = (classes 3 false).2.2 * theta N (phiR 3 false)) :=
  ⟨cores_eq_phiR 0 true rels0H cert0H N, cores_eq_phiR 0 false rels0G cert0G N,
    cores_eq_phiR 1 true rels1H cert1H N, cores_eq_phiR 1 false rels1G cert1G N,
    cores_eq_phiR 2 true rels2H cert2H N, cores_eq_phiR 2 false rels2G cert2G N,
    cores_eq_phiR 3 true rels3H cert3H N, cores_eq_phiR 3 false rels3G cert3G N⟩

end Pi
