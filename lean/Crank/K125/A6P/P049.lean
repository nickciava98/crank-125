import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 533311688..544195599. -/
theorem Crank.K125.A6P.p049 : CrankFast.A6Run.checkRange6 533311688 10883912 = true := by native_decide
