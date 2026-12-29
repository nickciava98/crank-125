import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 468008216..478892127. -/
theorem Crank.K125.A6P.p043 : CrankFast.A6Run.checkRange6 468008216 10883912 = true := by native_decide
