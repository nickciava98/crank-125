import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 32651736..43535647. -/
theorem Crank.K125.A6P.p003 : CrankFast.A6Run.checkRange6 32651736 10883912 = true := by native_decide
