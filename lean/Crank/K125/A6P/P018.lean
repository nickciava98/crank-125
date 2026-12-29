import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 195910416..206794327. -/
theorem Crank.K125.A6P.p018 : CrankFast.A6Run.checkRange6 195910416 10883912 = true := by native_decide
