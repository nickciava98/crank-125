import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1001319904..1012203815. -/
theorem Crank.K125.A6P.p092 : CrankFast.A6Run.checkRange6 1001319904 10883912 = true := by native_decide
