import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 925132520..936016431. -/
theorem Crank.K125.A6P.p085 : CrankFast.A6Run.checkRange6 925132520 10883912 = true := by native_decide
