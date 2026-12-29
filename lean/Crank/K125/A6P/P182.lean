import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1980871984..1991755895. -/
theorem Crank.K125.A6P.p182 : CrankFast.A6Run.checkRange6 1980871984 10883912 = true := by native_decide
