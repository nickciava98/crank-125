import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 0..10883911. -/
theorem Crank.K125.A6P.p000 : CrankFast.A6Run.checkRange6 0 10883912 = true := by native_decide
