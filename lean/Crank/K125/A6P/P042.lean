import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 457124304..468008215. -/
theorem Crank.K125.A6P.p042 : CrankFast.A6Run.checkRange6 457124304 10883912 = true := by native_decide
