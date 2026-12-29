import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 380936920..391820831. -/
theorem Crank.K125.A6P.p035 : CrankFast.A6Run.checkRange6 380936920 10883912 = true := by native_decide
