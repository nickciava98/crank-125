import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 674802544..685686455. -/
theorem Crank.K125.A6P.p062 : CrankFast.A6Run.checkRange6 674802544 10883912 = true := by native_decide
