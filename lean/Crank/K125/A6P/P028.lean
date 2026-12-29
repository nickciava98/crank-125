import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 304749536..315633447. -/
theorem Crank.K125.A6P.p028 : CrankFast.A6Run.checkRange6 304749536 10883912 = true := by native_decide
