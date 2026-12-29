import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1948220248..1959104159. -/
theorem Crank.K125.A6P.p179 : CrankFast.A6Run.checkRange6 1948220248 10883912 = true := by native_decide
