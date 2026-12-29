import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1077507288..1088391199. -/
theorem Crank.K125.A6P.p099 : CrankFast.A6Run.checkRange6 1077507288 10883912 = true := by native_decide
