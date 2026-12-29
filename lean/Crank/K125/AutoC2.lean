import Crank.K125.AutoDefs
/-! K125, automata: `native_decide` on the transition tables 11..15. -/
namespace Crank.K125.Auto

theorem part2 : checkL 124 ((deltas.drop 6).drop 5) = true := by native_decide

end Crank.K125.Auto
