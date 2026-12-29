import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1121042936..1131926847. -/
theorem Crank.K125.A6P.p103 : CrankFast.A6Run.checkRange6 1121042936 10883912 = true := by native_decide
