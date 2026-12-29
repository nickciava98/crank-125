import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 21767824..32651735. -/
theorem Crank.K125.A6P.p002 : CrankFast.A6Run.checkRange6 21767824 10883912 = true := by native_decide
