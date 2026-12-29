import Crank.K125.AutoDefs
/-! K125, automata: `native_decide` on the transition tables 6..10. -/
namespace Crank.K125.Auto

theorem part1 : checkL 124 ((deltas.drop 6).take 5) = true := by native_decide

end Crank.K125.Auto
