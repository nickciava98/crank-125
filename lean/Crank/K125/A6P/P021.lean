import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 228562152..239446063. -/
theorem Crank.K125.A6P.p021 : CrankFast.A6Run.checkRange6 228562152 10883912 = true := by native_decide
