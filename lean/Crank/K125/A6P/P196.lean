import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 2133246752..2144130663. -/
theorem Crank.K125.A6P.p196 : CrankFast.A6Run.checkRange6 2133246752 10883912 = true := by native_decide
