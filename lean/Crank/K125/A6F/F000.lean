import CrankSix.A6Facts
/-! K125, automata with 6 states: `native_decide` on the facts of the transition codes 0..43535646. -/
theorem Crank.K125.A6F.f000 : CrankFast.A6Norm.factsRange6 0 43535647 = true := by native_decide
