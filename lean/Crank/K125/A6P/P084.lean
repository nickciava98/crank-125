import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 914248608..925132519. -/
theorem Crank.K125.A6P.p084 : CrankFast.A6Run.checkRange6 914248608 10883912 = true := by native_decide
