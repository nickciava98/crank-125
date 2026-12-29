import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 391820832..402704743. -/
theorem Crank.K125.A6P.p036 : CrankFast.A6Run.checkRange6 391820832 10883912 = true := by native_decide
