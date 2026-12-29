import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1414908560..1425792471. -/
theorem Crank.K125.A6P.p130 : CrankFast.A6Run.checkRange6 1414908560 10883912 = true := by native_decide
