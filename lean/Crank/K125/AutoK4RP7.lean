import CrankFast.AutoK4R
/-! K125, automata with 4 states read from the right: `native_decide` on the transition codes 52122..59273. -/
namespace Crank.K125.AutoK4

theorem rpart7 : CrankFast.checkR4R 124 52122 7152 = true := by native_decide

end Crank.K125.AutoK4
