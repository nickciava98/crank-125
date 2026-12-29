import CrankFast.AutoK4
/-! K125, automata with 4 states: `native_decide` on the transition codes 7674..15353. -/
namespace Crank.K125.AutoK4

theorem kpart1 : CrankFast.checkR4 124 7674 7680 = true := by native_decide

end Crank.K125.AutoK4
