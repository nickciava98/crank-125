import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 272097800..282981711. -/
theorem Crank.K125.A6P.p025 : CrankFast.A6Run.checkRange6 272097800 10883912 = true := by native_decide
