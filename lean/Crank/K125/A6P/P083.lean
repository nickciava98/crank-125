import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 903364696..914248607. -/
theorem Crank.K125.A6P.p083 : CrankFast.A6Run.checkRange6 903364696 10883912 = true := by native_decide
