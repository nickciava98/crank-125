import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 217678240..228562151. -/
theorem Crank.K125.A6P.p020 : CrankFast.A6Run.checkRange6 217678240 10883912 = true := by native_decide
