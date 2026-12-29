import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 413588656..424472567. -/
theorem Crank.K125.A6P.p038 : CrankFast.A6Run.checkRange6 413588656 10883912 = true := by native_decide
