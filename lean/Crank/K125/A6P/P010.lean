import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 108839120..119723031. -/
theorem Crank.K125.A6P.p010 : CrankFast.A6Run.checkRange6 108839120 10883912 = true := by native_decide
