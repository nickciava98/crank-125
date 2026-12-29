import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 261213888..272097799. -/
theorem Crank.K125.A6P.p024 : CrankFast.A6Run.checkRange6 261213888 10883912 = true := by native_decide
