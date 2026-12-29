import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 663918632..674802543. -/
theorem Crank.K125.A6P.p061 : CrankFast.A6Run.checkRange6 663918632 10883912 = true := by native_decide
