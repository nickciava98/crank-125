import Crank.K125.AutoDefs
/-! K125, automata: `native_decide` on the transition tables 0..5. -/
namespace Crank.K125.Auto

theorem part0 : checkL 124 (deltas.take 6) = true := by native_decide

end Crank.K125.Auto
