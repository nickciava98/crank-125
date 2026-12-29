import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 946900344..957784255. -/
theorem Crank.K125.A6P.p087 : CrankFast.A6Run.checkRange6 946900344 10883912 = true := by native_decide
