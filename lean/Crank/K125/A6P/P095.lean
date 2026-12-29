import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1033971640..1044855551. -/
theorem Crank.K125.A6P.p095 : CrankFast.A6Run.checkRange6 1033971640 10883912 = true := by native_decide
