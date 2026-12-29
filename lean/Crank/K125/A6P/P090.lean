import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 979552080..990435991. -/
theorem Crank.K125.A6P.p090 : CrankFast.A6Run.checkRange6 979552080 10883912 = true := by native_decide
