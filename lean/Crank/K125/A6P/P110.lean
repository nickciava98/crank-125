import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1197230320..1208114231. -/
theorem Crank.K125.A6P.p110 : CrankFast.A6Run.checkRange6 1197230320 10883912 = true := by native_decide
