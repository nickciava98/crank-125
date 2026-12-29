import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 794525576..805409487. -/
theorem Crank.K125.A6P.p073 : CrankFast.A6Run.checkRange6 794525576 10883912 = true := by native_decide
