import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 174142592..185026503. -/
theorem Crank.K125.A6P.p016 : CrankFast.A6Run.checkRange6 174142592 10883912 = true := by native_decide
