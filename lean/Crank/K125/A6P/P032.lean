import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 348285184..359169095. -/
theorem Crank.K125.A6P.p032 : CrankFast.A6Run.checkRange6 348285184 10883912 = true := by native_decide
