import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 2155014576..2165898487. -/
theorem Crank.K125.A6P.p198 : CrankFast.A6Run.checkRange6 2155014576 10883912 = true := by native_decide
