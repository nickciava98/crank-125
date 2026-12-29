import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 555079512..565963423. -/
theorem Crank.K125.A6P.p051 : CrankFast.A6Run.checkRange6 555079512 10883912 = true := by native_decide
