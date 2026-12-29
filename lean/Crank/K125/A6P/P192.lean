import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 2089711104..2100595015. -/
theorem Crank.K125.A6P.p192 : CrankFast.A6Run.checkRange6 2089711104 10883912 = true := by native_decide
