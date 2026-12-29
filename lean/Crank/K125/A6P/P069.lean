import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 750989928..761873839. -/
theorem Crank.K125.A6P.p069 : CrankFast.A6Run.checkRange6 750989928 10883912 = true := by native_decide
