import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 2002639808..2013523719. -/
theorem Crank.K125.A6P.p184 : CrankFast.A6Run.checkRange6 2002639808 10883912 = true := by native_decide
