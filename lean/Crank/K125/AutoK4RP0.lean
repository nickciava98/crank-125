import CrankFast.AutoK4R
/-! K125, automata with 4 states read from the right: `native_decide` on the transition codes 0..7673. -/
namespace Crank.K125.AutoK4

theorem rpart0 : CrankFast.checkR4R 124 0 7674 = true := by native_decide

end Crank.K125.AutoK4
