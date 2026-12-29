import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 2067943280..2078827191. -/
theorem Crank.K125.A6P.p190 : CrankFast.A6Run.checkRange6 2067943280 10883912 = true := by native_decide
