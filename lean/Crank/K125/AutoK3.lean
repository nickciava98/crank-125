import Crank.K125.AutoKDefs
/-! K125, automata with 3 states: `native_decide` on the transition tables 243..323. -/
namespace Crank.K125.AutoK

theorem cpart3 : CrankFast.checkL3 124 ((CrankFast.deltas3.drop 243).take 81) = true := by native_decide

end Crank.K125.AutoK
