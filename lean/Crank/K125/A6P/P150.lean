import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1632586800..1643470711. -/
theorem Crank.K125.A6P.p150 : CrankFast.A6Run.checkRange6 1632586800 10883912 = true := by native_decide
