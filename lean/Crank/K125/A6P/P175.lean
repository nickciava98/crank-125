import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1904684600..1915568511. -/
theorem Crank.K125.A6P.p175 : CrankFast.A6Run.checkRange6 1904684600 10883912 = true := by native_decide
