import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 2013523720..2024407631. -/
theorem Crank.K125.A6P.p185 : CrankFast.A6Run.checkRange6 2013523720 10883912 = true := by native_decide
