import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1099275112..1110159023. -/
theorem Crank.K125.A6P.p101 : CrankFast.A6Run.checkRange6 1099275112 10883912 = true := by native_decide
