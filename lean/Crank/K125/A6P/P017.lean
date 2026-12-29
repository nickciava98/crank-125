import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 185026504..195910415. -/
theorem Crank.K125.A6P.p017 : CrankFast.A6Run.checkRange6 185026504 10883912 = true := by native_decide
