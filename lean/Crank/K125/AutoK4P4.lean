import CrankFast.AutoK4
/-! K125, automata with 4 states: `native_decide` on the transition codes 29610..36761. -/
namespace Crank.K125.AutoK4

theorem kpart4 : CrankFast.checkR4 124 29610 7152 = true := by native_decide

end Crank.K125.AutoK4
