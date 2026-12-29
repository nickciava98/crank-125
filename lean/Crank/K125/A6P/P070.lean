import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 761873840..772757751. -/
theorem Crank.K125.A6P.p070 : CrankFast.A6Run.checkRange6 761873840 10883912 = true := by native_decide
