import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1959104160..1969988071. -/
theorem Crank.K125.A6P.p180 : CrankFast.A6Run.checkRange6 1959104160 10883912 = true := by native_decide
