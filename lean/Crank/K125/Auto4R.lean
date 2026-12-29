import Crank.K125.AutoK4RDefs
import Crank.K125.AutoK4RP0
import Crank.K125.AutoK4RP1
import Crank.K125.AutoK4RP2
import Crank.K125.AutoK4RP3
import Crank.K125.AutoK4RP4
import Crank.K125.AutoK4RP5
import Crank.K125.AutoK4RP6
import Crank.K125.AutoK4RP7
import Crank.K125.AutoK4RP8
/-! # K125: no additive automaton with at most 4 states, read from the right, is equidistributed mod 5 on `E_124`

Reductions in `AutoK4RDefs` (`auto4R_of_check`); the nine `native_decide` parts `AutoK4RP0..8` run the precompiled
checker `CrankFast.checkD4R` on the 65 536 transition codes. Contains `Crank.K125.AutoK.auto3R_cert`. -/
namespace Crank.K125.AutoK4
open Crank Crank.K125 Crank.K125.AutoK

theorem checkR4R_spec (N lo len : ℕ) (h : CrankFast.checkR4R N lo len = true) :
    ∀ c, lo ≤ c → c < lo + len → CrankFast.checkD4R N c = true := by
  intro c h1 h2
  have := List.all_eq_true.mp h (c - lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_cancel' h1] at this

theorem checkR_all : ∀ c < 65536, CrankFast.checkD4R 124 c = true := by
  intro c hc
  rcases Nat.lt_or_ge c 7674 with h | h
  · exact checkR4R_spec _ _ _ rpart0 c (by omega) (by omega)
  rcases Nat.lt_or_ge c 15354 with h | h
  · exact checkR4R_spec _ _ _ rpart1 c (by omega) (by omega)
  rcases Nat.lt_or_ge c 22498 with h | h
  · exact checkR4R_spec _ _ _ rpart2 c (by omega) (by omega)
  rcases Nat.lt_or_ge c 29610 with h | h
  · exact checkR4R_spec _ _ _ rpart3 c (by omega) (by omega)
  rcases Nat.lt_or_ge c 36762 with h | h
  · exact checkR4R_spec _ _ _ rpart4 c (by omega) (by omega)
  rcases Nat.lt_or_ge c 44442 with h | h
  · exact checkR4R_spec _ _ _ rpart5 c (by omega) (by omega)
  rcases Nat.lt_or_ge c 52122 with h | h
  · exact checkR4R_spec _ _ _ rpart6 c (by omega) (by omega)
  rcases Nat.lt_or_ge c 59274 with h | h
  · exact checkR4R_spec _ _ _ rpart7 c (by omega) (by omega)
  exact checkR4R_spec _ _ _ rpart8 c (by omega) (by omega)

/-- **No additive automaton with at most 4 states, read from the right, is equidistributed mod 5 on `E_124`.** -/
theorem auto4R_cert (δ : Fin 4 → Fin 2 → Fin 4) (a : Fin 4 → Fin 2 → ZMod 5) (f : Fin 4 → ZMod 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (stat δ a f w.reverse).val = r)).length : ℤ)) :=
  auto4R_of_check checkR_all δ a f

end Crank.K125.AutoK4
