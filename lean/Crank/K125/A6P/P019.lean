import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 206794328..217678239. -/
theorem Crank.K125.A6P.p019 : CrankFast.A6Run.checkRange6 206794328 10883912 = true := by native_decide
