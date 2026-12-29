import CrankFast.AutoK4R
/-! K125, automata with 4 states read from the right: `native_decide` on the transition codes 29610..36761. -/
namespace Crank.K125.AutoK4

theorem rpart4 : CrankFast.checkR4R 124 29610 7152 = true := by native_decide

end Crank.K125.AutoK4
