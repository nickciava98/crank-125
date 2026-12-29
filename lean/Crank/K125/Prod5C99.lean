import Crank.K125.Prod5
/-! # `Π(3,5)` at `N = 99`: the `native_decide` check -/
namespace Crank.K125.Prod5

theorem check99 : check5 99 = true := by native_decide

/-- **No product form of `Π(3,5)` is equidistributed mod 125 on the partitions of 99.** -/
theorem prod5_cert_99 :
    ∀ e ∈ Theta5, ¬ Equi (fun r : Fin 125 => (Dist5 99 e).coeff ((r : ℕ) : ZMod 125)) :=
  cert_of_check 99 check99

end Crank.K125.Prod5
