import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 424472568..435356479. -/
theorem Crank.K125.A6P.p039 : CrankFast.A6Run.checkRange6 424472568 10883912 = true := by native_decide
