import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 2144130664..2155014575. -/
theorem Crank.K125.A6P.p197 : CrankFast.A6Run.checkRange6 2144130664 10883912 = true := by native_decide
