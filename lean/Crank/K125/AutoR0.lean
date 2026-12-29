import Crank.K125.AutoRDefs
/-! K125, automata with 3 states read from the right: `native_decide` on the transition tables 0..80. -/
namespace Crank.K125.AutoK

theorem rpart0 : CrankFast.checkL3R 124 (CrankFast.deltas3.take 81) = true := by native_decide

end Crank.K125.AutoK
