import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1023087728..1033971639. -/
theorem Crank.K125.A6P.p094 : CrankFast.A6Run.checkRange6 1023087728 10883912 = true := by native_decide
