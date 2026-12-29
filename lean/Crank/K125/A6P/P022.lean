import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 239446064..250329975. -/
theorem Crank.K125.A6P.p022 : CrankFast.A6Run.checkRange6 239446064 10883912 = true := by native_decide
