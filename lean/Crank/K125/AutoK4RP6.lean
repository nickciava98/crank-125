import CrankFast.AutoK4R
/-! K125, automata with 4 states read from the right: `native_decide` on the transition codes 44442..52121. -/
namespace Crank.K125.AutoK4

theorem rpart6 : CrankFast.checkR4R 124 44442 7680 = true := by native_decide

end Crank.K125.AutoK4
