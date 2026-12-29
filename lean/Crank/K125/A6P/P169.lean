import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1839381128..1850265039. -/
theorem Crank.K125.A6P.p169 : CrankFast.A6Run.checkRange6 1839381128 10883912 = true := by native_decide
