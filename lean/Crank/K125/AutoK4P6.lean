import CrankFast.AutoK4
/-! K125, automata with 4 states: `native_decide` on the transition codes 44442..52121. -/
namespace Crank.K125.AutoK4

theorem kpart6 : CrankFast.checkR4 124 44442 7680 = true := by native_decide

end Crank.K125.AutoK4
