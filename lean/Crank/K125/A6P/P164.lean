import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1784961568..1795845479. -/
theorem Crank.K125.A6P.p164 : CrankFast.A6Run.checkRange6 1784961568 10883912 = true := by native_decide
