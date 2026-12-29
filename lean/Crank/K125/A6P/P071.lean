import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 772757752..783641663. -/
theorem Crank.K125.A6P.p071 : CrankFast.A6Run.checkRange6 772757752 10883912 = true := by native_decide
