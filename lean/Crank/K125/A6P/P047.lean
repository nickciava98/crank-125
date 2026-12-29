import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 511543864..522427775. -/
theorem Crank.K125.A6P.p047 : CrankFast.A6Run.checkRange6 511543864 10883912 = true := by native_decide
