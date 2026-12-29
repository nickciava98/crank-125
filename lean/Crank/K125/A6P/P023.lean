import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 250329976..261213887. -/
theorem Crank.K125.A6P.p023 : CrankFast.A6Run.checkRange6 250329976 10883912 = true := by native_decide
