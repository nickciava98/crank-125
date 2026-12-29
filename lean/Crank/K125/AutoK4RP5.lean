import CrankFast.AutoK4R
/-! K125, automata with 4 states read from the right: `native_decide` on the transition codes 36762..44441. -/
namespace Crank.K125.AutoK4

theorem rpart5 : CrankFast.checkR4R 124 36762 7680 = true := by native_decide

end Crank.K125.AutoK4
