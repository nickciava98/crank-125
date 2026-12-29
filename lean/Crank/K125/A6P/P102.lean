import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1110159024..1121042935. -/
theorem Crank.K125.A6P.p102 : CrankFast.A6Run.checkRange6 1110159024 10883912 = true := by native_decide
