import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 2100595016..2111478927. -/
theorem Crank.K125.A6P.p193 : CrankFast.A6Run.checkRange6 2100595016 10883912 = true := by native_decide
