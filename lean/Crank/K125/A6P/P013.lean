import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 141490856..152374767. -/
theorem Crank.K125.A6P.p013 : CrankFast.A6Run.checkRange6 141490856 10883912 = true := by native_decide
