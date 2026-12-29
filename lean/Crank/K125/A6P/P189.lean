import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 2057059368..2067943279. -/
theorem Crank.K125.A6P.p189 : CrankFast.A6Run.checkRange6 2057059368 10883912 = true := by native_decide
