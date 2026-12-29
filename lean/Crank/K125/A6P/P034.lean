import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 370053008..380936919. -/
theorem Crank.K125.A6P.p034 : CrankFast.A6Run.checkRange6 370053008 10883912 = true := by native_decide
