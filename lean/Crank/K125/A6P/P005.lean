import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 54419560..65303471. -/
theorem Crank.K125.A6P.p005 : CrankFast.A6Run.checkRange6 54419560 10883912 = true := by native_decide
