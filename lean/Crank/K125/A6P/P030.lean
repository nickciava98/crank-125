import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 326517360..337401271. -/
theorem Crank.K125.A6P.p030 : CrankFast.A6Run.checkRange6 326517360 10883912 = true := by native_decide
