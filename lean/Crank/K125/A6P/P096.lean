import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1044855552..1055739463. -/
theorem Crank.K125.A6P.p096 : CrankFast.A6Run.checkRange6 1044855552 10883912 = true := by native_decide
