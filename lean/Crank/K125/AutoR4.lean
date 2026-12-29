import Crank.K125.AutoRDefs
/-! K125, automata with 3 states read from the right: `native_decide` on the transition tables 324..404. -/
namespace Crank.K125.AutoK

theorem rpart4 : CrankFast.checkL3R 124 ((CrankFast.deltas3.drop 324).take 81) = true := by native_decide

end Crank.K125.AutoK
