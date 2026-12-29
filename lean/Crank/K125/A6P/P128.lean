import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1393140736..1404024647. -/
theorem Crank.K125.A6P.p128 : CrankFast.A6Run.checkRange6 1393140736 10883912 = true := by native_decide
