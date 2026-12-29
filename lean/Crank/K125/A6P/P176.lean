import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1915568512..1926452423. -/
theorem Crank.K125.A6P.p176 : CrankFast.A6Run.checkRange6 1915568512 10883912 = true := by native_decide
