import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 565963424..576847335. -/
theorem Crank.K125.A6P.p052 : CrankFast.A6Run.checkRange6 565963424 10883912 = true := by native_decide
