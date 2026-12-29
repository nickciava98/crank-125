import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1360489000..1371372911. -/
theorem Crank.K125.A6P.p125 : CrankFast.A6Run.checkRange6 1360489000 10883912 = true := by native_decide
