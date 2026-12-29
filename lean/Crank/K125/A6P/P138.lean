import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1501979856..1512863767. -/
theorem Crank.K125.A6P.p138 : CrankFast.A6Run.checkRange6 1501979856 10883912 = true := by native_decide
