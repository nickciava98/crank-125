import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1131926848..1142810759. -/
theorem Crank.K125.A6P.p104 : CrankFast.A6Run.checkRange6 1131926848 10883912 = true := by native_decide
