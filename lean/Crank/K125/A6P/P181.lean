import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1969988072..1980871983. -/
theorem Crank.K125.A6P.p181 : CrankFast.A6Run.checkRange6 1969988072 10883912 = true := by native_decide
