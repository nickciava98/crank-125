import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1338721176..1349605087. -/
theorem Crank.K125.A6P.p123 : CrankFast.A6Run.checkRange6 1338721176 10883912 = true := by native_decide
