import CrankSix.A6Run
/-! K125, automata with 6 states: `native_decide` on the transition codes 1208114232..1218998143. -/
theorem Crank.K125.A6P.p111 : CrankFast.A6Run.checkRange6 1208114232 10883912 = true := by native_decide
