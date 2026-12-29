import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 544195600..555079511. -/
theorem Crank.K125.A6P.p050 : CrankFast.A6Run.checkRange6 544195600 10883912 = true := by native_decide
