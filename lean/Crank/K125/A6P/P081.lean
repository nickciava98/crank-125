import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 881596872..892480783. -/
theorem Crank.K125.A6P.p081 : CrankFast.A6Run.checkRange6 881596872 10883912 = true := by native_decide
