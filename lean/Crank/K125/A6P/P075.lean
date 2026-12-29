import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 816293400..827177311. -/
theorem Crank.K125.A6P.p075 : CrankFast.A6Run.checkRange6 816293400 10883912 = true := by native_decide
