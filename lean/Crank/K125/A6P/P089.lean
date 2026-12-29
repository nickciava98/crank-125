import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 968668168..979552079. -/
theorem Crank.K125.A6P.p089 : CrankFast.A6Run.checkRange6 968668168 10883912 = true := by native_decide
