import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1186346408..1197230319. -/
theorem Crank.K125.A6P.p109 : CrankFast.A6Run.checkRange6 1186346408 10883912 = true := by native_decide
