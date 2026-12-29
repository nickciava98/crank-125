import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1306069440..1316953351. -/
theorem Crank.K125.A6P.p120 : CrankFast.A6Run.checkRange6 1306069440 10883912 = true := by native_decide
