import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 848945136..859829047. -/
theorem Crank.K125.A6P.p078 : CrankFast.A6Run.checkRange6 848945136 10883912 = true := by native_decide
