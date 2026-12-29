import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 990435992..1001319903. -/
theorem Crank.K125.A6P.p091 : CrankFast.A6Run.checkRange6 990435992 10883912 = true := by native_decide
