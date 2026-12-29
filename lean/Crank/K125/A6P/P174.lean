import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1893800688..1904684599. -/
theorem Crank.K125.A6P.p174 : CrankFast.A6Run.checkRange6 1893800688 10883912 = true := by native_decide
