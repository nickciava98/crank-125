import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1763193744..1774077655. -/
theorem Crank.K125.A6P.p162 : CrankFast.A6Run.checkRange6 1763193744 10883912 = true := by native_decide
