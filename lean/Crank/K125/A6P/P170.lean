import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1850265040..1861148951. -/
theorem Crank.K125.A6P.p170 : CrankFast.A6Run.checkRange6 1850265040 10883912 = true := by native_decide
