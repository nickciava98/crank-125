import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1240765968..1251649879. -/
theorem Crank.K125.A6P.p114 : CrankFast.A6Run.checkRange6 1240765968 10883912 = true := by native_decide
