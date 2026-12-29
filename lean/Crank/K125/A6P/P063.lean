import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 685686456..696570367. -/
theorem Crank.K125.A6P.p063 : CrankFast.A6Run.checkRange6 685686456 10883912 = true := by native_decide
