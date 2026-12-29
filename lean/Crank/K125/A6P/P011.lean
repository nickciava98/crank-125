import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 119723032..130606943. -/
theorem Crank.K125.A6P.p011 : CrankFast.A6Run.checkRange6 119723032 10883912 = true := by native_decide
