import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1142810760..1153694671. -/
theorem Crank.K125.A6P.p105 : CrankFast.A6Run.checkRange6 1142810760 10883912 = true := by native_decide
