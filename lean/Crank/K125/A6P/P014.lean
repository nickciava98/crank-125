import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 152374768..163258679. -/
theorem Crank.K125.A6P.p014 : CrankFast.A6Run.checkRange6 152374768 10883912 = true := by native_decide
