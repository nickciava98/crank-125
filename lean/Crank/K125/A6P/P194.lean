import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 2111478928..2122362839. -/
theorem Crank.K125.A6P.p194 : CrankFast.A6Run.checkRange6 2111478928 10883912 = true := by native_decide
