import CrankFast.AutoK4
/-! K125, automata with 4 states: `native_decide` on the transition codes 15354..22497. -/
namespace Crank.K125.AutoK4

theorem kpart2 : CrankFast.checkR4 124 15354 7144 = true := by native_decide

end Crank.K125.AutoK4
