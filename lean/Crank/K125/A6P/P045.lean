import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 489776040..500659951. -/
theorem Crank.K125.A6P.p045 : CrankFast.A6Run.checkRange6 489776040 10883912 = true := by native_decide
