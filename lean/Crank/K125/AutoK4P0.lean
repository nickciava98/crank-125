import CrankFast.AutoK4
/-! K125, automata with 4 states: `native_decide` on the transition codes 0..7673. -/
namespace Crank.K125.AutoK4

theorem kpart0 : CrankFast.checkR4 124 0 7674 = true := by native_decide

end Crank.K125.AutoK4
