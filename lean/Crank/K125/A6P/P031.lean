import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 337401272..348285183. -/
theorem Crank.K125.A6P.p031 : CrankFast.A6Run.checkRange6 337401272 10883912 = true := by native_decide
