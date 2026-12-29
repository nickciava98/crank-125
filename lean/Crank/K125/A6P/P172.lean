import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1872032864..1882916775. -/
theorem Crank.K125.A6P.p172 : CrankFast.A6Run.checkRange6 1872032864 10883912 = true := by native_decide
