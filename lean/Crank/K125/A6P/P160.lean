import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1741425920..1752309831. -/
theorem Crank.K125.A6P.p160 : CrankFast.A6Run.checkRange6 1741425920 10883912 = true := by native_decide
