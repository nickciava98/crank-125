import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1066623376..1077507287. -/
theorem Crank.K125.A6P.p098 : CrankFast.A6Run.checkRange6 1066623376 10883912 = true := by native_decide
