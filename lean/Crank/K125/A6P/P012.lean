import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 130606944..141490855. -/
theorem Crank.K125.A6P.p012 : CrankFast.A6Run.checkRange6 130606944 10883912 = true := by native_decide
