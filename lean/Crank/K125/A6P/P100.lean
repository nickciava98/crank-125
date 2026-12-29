import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1088391200..1099275111. -/
theorem Crank.K125.A6P.p100 : CrankFast.A6Run.checkRange6 1088391200 10883912 = true := by native_decide
