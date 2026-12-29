import CrankFast.AutoK4
/-! K125, automata with 4 states: `native_decide` on the transition codes 52122..59273. -/
namespace Crank.K125.AutoK4

theorem kpart7 : CrankFast.checkR4 124 52122 7152 = true := by native_decide

end Crank.K125.AutoK4
