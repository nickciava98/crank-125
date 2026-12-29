import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 282981712..293865623. -/
theorem Crank.K125.A6P.p026 : CrankFast.A6Run.checkRange6 282981712 10883912 = true := by native_decide
