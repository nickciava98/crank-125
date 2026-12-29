import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 2122362840..2133246751. -/
theorem Crank.K125.A6P.p195 : CrankFast.A6Run.checkRange6 2122362840 10883912 = true := by native_decide
