import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 598615160..609499071. -/
theorem Crank.K125.A6P.p055 : CrankFast.A6Run.checkRange6 598615160 10883912 = true := by native_decide
