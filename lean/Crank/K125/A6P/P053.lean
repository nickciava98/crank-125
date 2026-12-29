import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 576847336..587731247. -/
theorem Crank.K125.A6P.p053 : CrankFast.A6Run.checkRange6 576847336 10883912 = true := by native_decide
