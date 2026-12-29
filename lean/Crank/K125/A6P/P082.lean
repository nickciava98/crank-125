import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 892480784..903364695. -/
theorem Crank.K125.A6P.p082 : CrankFast.A6Run.checkRange6 892480784 10883912 = true := by native_decide
