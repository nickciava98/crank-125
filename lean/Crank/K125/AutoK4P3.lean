import CrankFast.AutoK4
/-! K125, automata with 4 states: `native_decide` on the transition codes 22498..29609. -/
namespace Crank.K125.AutoK4

theorem kpart3 : CrankFast.checkR4 124 22498 7112 = true := by native_decide

end Crank.K125.AutoK4
