import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1251649880..1262533791. -/
theorem Crank.K125.A6P.p115 : CrankFast.A6Run.checkRange6 1251649880 10883912 = true := by native_decide
