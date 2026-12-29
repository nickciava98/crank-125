import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 43535648..54419559. -/
theorem Crank.K125.A6P.p004 : CrankFast.A6Run.checkRange6 43535648 10883912 = true := by native_decide
