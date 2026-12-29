import Crank.K125.AutoRDefs
/-! K125, automata with 3 states read from the right: `native_decide` on the transition tables 648..728. -/
namespace Crank.K125.AutoK

theorem rpart8 : CrankFast.checkL3R 124 ((CrankFast.deltas3.drop 648).take 81) = true := by native_decide

end Crank.K125.AutoK
