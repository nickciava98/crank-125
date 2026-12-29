import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1404024648..1414908559. -/
theorem Crank.K125.A6P.p129 : CrankFast.A6Run.checkRange6 1404024648 10883912 = true := by native_decide
