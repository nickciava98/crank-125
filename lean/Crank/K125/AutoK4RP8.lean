import CrankFast.AutoK4R
/-! K125, automata with 4 states read from the right: `native_decide` on the transition codes 59274..65535. -/
namespace Crank.K125.AutoK4

theorem rpart8 : CrankFast.checkR4R 124 59274 6262 = true := by native_decide

end Crank.K125.AutoK4
