import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1012203816..1023087727. -/
theorem Crank.K125.A6P.p093 : CrankFast.A6Run.checkRange6 1012203816 10883912 = true := by native_decide
