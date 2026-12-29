import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 435356480..446240391. -/
theorem Crank.K125.A6P.p040 : CrankFast.A6Run.checkRange6 435356480 10883912 = true := by native_decide
