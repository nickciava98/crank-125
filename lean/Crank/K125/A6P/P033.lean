import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 359169096..370053007. -/
theorem Crank.K125.A6P.p033 : CrankFast.A6Run.checkRange6 359169096 10883912 = true := by native_decide
