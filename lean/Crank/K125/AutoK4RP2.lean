import CrankFast.AutoK4R
/-! K125, automata with 4 states read from the right: `native_decide` on the transition codes 15354..22497. -/
namespace Crank.K125.AutoK4

theorem rpart2 : CrankFast.checkR4R 124 15354 7144 = true := by native_decide

end Crank.K125.AutoK4
