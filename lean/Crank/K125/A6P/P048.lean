import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 522427776..533311687. -/
theorem Crank.K125.A6P.p048 : CrankFast.A6Run.checkRange6 522427776 10883912 = true := by native_decide
