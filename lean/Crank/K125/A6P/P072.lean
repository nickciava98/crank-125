import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 783641664..794525575. -/
theorem Crank.K125.A6P.p072 : CrankFast.A6Run.checkRange6 783641664 10883912 = true := by native_decide
