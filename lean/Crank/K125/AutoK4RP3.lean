import CrankFast.AutoK4R
/-! K125, automata with 4 states read from the right: `native_decide` on the transition codes 22498..29609. -/
namespace Crank.K125.AutoK4

theorem rpart3 : CrankFast.checkR4R 124 22498 7112 = true := by native_decide

end Crank.K125.AutoK4
