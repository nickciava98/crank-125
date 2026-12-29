import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 65303472..76187383. -/
theorem Crank.K125.A6P.p006 : CrankFast.A6Run.checkRange6 65303472 10883912 = true := by native_decide
