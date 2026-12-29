import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 446240392..457124303. -/
theorem Crank.K125.A6P.p041 : CrankFast.A6Run.checkRange6 446240392 10883912 = true := by native_decide
