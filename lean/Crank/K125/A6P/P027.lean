import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 293865624..304749535. -/
theorem Crank.K125.A6P.p027 : CrankFast.A6Run.checkRange6 293865624 10883912 = true := by native_decide
