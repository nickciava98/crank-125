import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 2165898488..2176782335. -/
theorem Crank.K125.A6P.p199 : CrankFast.A6Run.checkRange6 2165898488 10883848 = true := by native_decide
