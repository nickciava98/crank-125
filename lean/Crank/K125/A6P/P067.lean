import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 729222104..740106015. -/
theorem Crank.K125.A6P.p067 : CrankFast.A6Run.checkRange6 729222104 10883912 = true := by native_decide
