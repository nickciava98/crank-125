import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 76187384..87071295. -/
theorem Crank.K125.A6P.p007 : CrankFast.A6Run.checkRange6 76187384 10883912 = true := by native_decide
