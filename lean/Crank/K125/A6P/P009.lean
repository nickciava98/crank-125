import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 97955208..108839119. -/
theorem Crank.K125.A6P.p009 : CrankFast.A6Run.checkRange6 97955208 10883912 = true := by native_decide
