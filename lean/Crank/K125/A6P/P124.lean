import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1349605088..1360488999. -/
theorem Crank.K125.A6P.p124 : CrankFast.A6Run.checkRange6 1349605088 10883912 = true := by native_decide
