import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 936016432..946900343. -/
theorem Crank.K125.A6P.p086 : CrankFast.A6Run.checkRange6 936016432 10883912 = true := by native_decide
