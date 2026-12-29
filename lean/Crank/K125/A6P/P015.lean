import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 163258680..174142591. -/
theorem Crank.K125.A6P.p015 : CrankFast.A6Run.checkRange6 163258680 10883912 = true := by native_decide
