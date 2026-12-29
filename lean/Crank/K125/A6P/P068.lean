import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 740106016..750989927. -/
theorem Crank.K125.A6P.p068 : CrankFast.A6Run.checkRange6 740106016 10883912 = true := by native_decide
