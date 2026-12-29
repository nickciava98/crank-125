import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 87071296..97955207. -/
theorem Crank.K125.A6P.p008 : CrankFast.A6Run.checkRange6 87071296 10883912 = true := by native_decide
