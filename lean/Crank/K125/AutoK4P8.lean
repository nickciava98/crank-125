import CrankFast.AutoK4
/-! K125, automata with 4 states: `native_decide` on the transition codes 59274..65535. -/
namespace Crank.K125.AutoK4

theorem kpart8 : CrankFast.checkR4 124 59274 6262 = true := by native_decide

end Crank.K125.AutoK4
