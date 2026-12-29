import CrankFast.AutoK4
/-! K125, automata with 4 states: `native_decide` on the transition codes 36762..44441. -/
namespace Crank.K125.AutoK4

theorem kpart5 : CrankFast.checkR4 124 36762 7680 = true := by native_decide

end Crank.K125.AutoK4
