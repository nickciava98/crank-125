import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 402704744..413588655. -/
theorem Crank.K125.A6P.p037 : CrankFast.A6Run.checkRange6 402704744 10883912 = true := by native_decide
