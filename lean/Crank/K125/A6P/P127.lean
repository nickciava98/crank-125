import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1382256824..1393140735. -/
theorem Crank.K125.A6P.p127 : CrankFast.A6Run.checkRange6 1382256824 10883912 = true := by native_decide
