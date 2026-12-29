import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 315633448..326517359. -/
theorem Crank.K125.A6P.p029 : CrankFast.A6Run.checkRange6 315633448 10883912 = true := by native_decide
