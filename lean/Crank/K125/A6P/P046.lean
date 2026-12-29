import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 500659952..511543863. -/
theorem Crank.K125.A6P.p046 : CrankFast.A6Run.checkRange6 500659952 10883912 = true := by native_decide
