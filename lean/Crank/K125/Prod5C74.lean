import Crank.K125.Prod5
/-! # `Π(3,5)` at `N = 74`: the `native_decide` check -/
namespace Crank.K125.Prod5

theorem check74 : check5 74 = true := by native_decide

/-- **No product form of `Π(3,5)` is equidistributed mod 125 on the partitions of 74.** -/
theorem prod5_cert_74 :
    ∀ e ∈ Theta5, ¬ Equi (fun r : Fin 125 => (Dist5 74 e).coeff ((r : ℕ) : ZMod 125)) :=
  cert_of_check 74 check74

end Crank.K125.Prod5
