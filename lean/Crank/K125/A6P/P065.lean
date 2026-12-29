import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 707454280..718338191. -/
theorem Crank.K125.A6P.p065 : CrankFast.A6Run.checkRange6 707454280 10883912 = true := by native_decide
