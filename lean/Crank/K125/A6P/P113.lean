import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1229882056..1240765967. -/
theorem Crank.K125.A6P.p113 : CrankFast.A6Run.checkRange6 1229882056 10883912 = true := by native_decide
