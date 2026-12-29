import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 696570368..707454279. -/
theorem Crank.K125.A6P.p064 : CrankFast.A6Run.checkRange6 696570368 10883912 = true := by native_decide
