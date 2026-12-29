import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 827177312..838061223. -/
theorem Crank.K125.A6P.p076 : CrankFast.A6Run.checkRange6 827177312 10883912 = true := by native_decide
