import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 2078827192..2089711103. -/
theorem Crank.K125.A6P.p191 : CrankFast.A6Run.checkRange6 2078827192 10883912 = true := by native_decide
