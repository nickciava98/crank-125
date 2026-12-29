import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 805409488..816293399. -/
theorem Crank.K125.A6P.p074 : CrankFast.A6Run.checkRange6 805409488 10883912 = true := by native_decide
