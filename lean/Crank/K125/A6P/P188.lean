import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 2046175456..2057059367. -/
theorem Crank.K125.A6P.p188 : CrankFast.A6Run.checkRange6 2046175456 10883912 = true := by native_decide
