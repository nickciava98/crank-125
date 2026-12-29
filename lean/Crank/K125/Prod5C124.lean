import Crank.K125.Prod5
/-! # `Π(3,5)` at `N = 124`: the `native_decide` check -/
namespace Crank.K125.Prod5

theorem check124 : check5 124 = true := by native_decide

/-- **No product form of `Π(3,5)` is equidistributed mod 125 on the partitions of 124.** -/
theorem prod5_cert_124 :
    ∀ e ∈ Theta5, ¬ Equi (fun r : Fin 125 => (Dist5 124 e).coeff ((r : ℕ) : ZMod 125)) :=
  cert_of_check 124 check124

end Crank.K125.Prod5
