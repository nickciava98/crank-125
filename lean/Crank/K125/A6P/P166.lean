import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1806729392..1817613303. -/
theorem Crank.K125.A6P.p166 : CrankFast.A6Run.checkRange6 1806729392 10883912 = true := by native_decide
