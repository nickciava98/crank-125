import CrankFast.AutoK4R
/-! K125, automata with 4 states read from the right: `native_decide` on the transition codes 7674..15353. -/
namespace Crank.K125.AutoK4

theorem rpart1 : CrankFast.checkR4R 124 7674 7680 = true := by native_decide

end Crank.K125.AutoK4
