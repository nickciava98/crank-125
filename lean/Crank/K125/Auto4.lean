import Crank.K125.AutoK4Defs
import Crank.K125.AutoK4P0
import Crank.K125.AutoK4P1
import Crank.K125.AutoK4P2
import Crank.K125.AutoK4P3
import Crank.K125.AutoK4P4
import Crank.K125.AutoK4P5
import Crank.K125.AutoK4P6
import Crank.K125.AutoK4P7
import Crank.K125.AutoK4P8
/-! # K125: no additive automaton with at most 4 states is equidistributed mod 5 on `E_124`

For every transition table `δ : Fin 4 → Fin 2 → Fin 4`, transition weights `a` and final weights `f` mod 5, the
statistic read from the left is not equidistributed mod 5 on `E_124` (`auto4_cert`). An automaton with fewer states
is one with four states and unreachable extra states, so this contains `Crank.K125.AutoK.auto3_cert`.
The reductions are proved in `AutoK4Defs` (`auto4_of_check`); the nine `native_decide` parts `AutoK4P0..8` run the
precompiled checker `CrankFast.checkD4` on the 65 536 transition codes (5 477 in BFS normal form). -/
namespace Crank.K125.AutoK4
open Crank Crank.K125 Crank.K125.AutoK

theorem checkR4_spec (N lo len : ℕ) (h : CrankFast.checkR4 N lo len = true) :
    ∀ c, lo ≤ c → c < lo + len → CrankFast.checkD4 N c = true := by
  intro c h1 h2
  have := List.all_eq_true.mp h (c - lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_cancel' h1] at this

theorem check_all : ∀ c < 65536, CrankFast.checkD4 124 c = true := by
  intro c hc
  rcases Nat.lt_or_ge c 7674 with h | h
  · exact checkR4_spec _ _ _ kpart0 c (by omega) (by omega)
  rcases Nat.lt_or_ge c 15354 with h | h
  · exact checkR4_spec _ _ _ kpart1 c (by omega) (by omega)
  rcases Nat.lt_or_ge c 22498 with h | h
  · exact checkR4_spec _ _ _ kpart2 c (by omega) (by omega)
  rcases Nat.lt_or_ge c 29610 with h | h
  · exact checkR4_spec _ _ _ kpart3 c (by omega) (by omega)
  rcases Nat.lt_or_ge c 36762 with h | h
  · exact checkR4_spec _ _ _ kpart4 c (by omega) (by omega)
  rcases Nat.lt_or_ge c 44442 with h | h
  · exact checkR4_spec _ _ _ kpart5 c (by omega) (by omega)
  rcases Nat.lt_or_ge c 52122 with h | h
  · exact checkR4_spec _ _ _ kpart6 c (by omega) (by omega)
  rcases Nat.lt_or_ge c 59274 with h | h
  · exact checkR4_spec _ _ _ kpart7 c (by omega) (by omega)
  exact checkR4_spec _ _ _ kpart8 c (by omega) (by omega)

/-- **No additive automaton with at most 4 states is equidistributed mod 5 on `E_124`.** -/
theorem auto4_cert (δ : Fin 4 → Fin 2 → Fin 4) (a : Fin 4 → Fin 2 → ZMod 5) (f : Fin 4 → ZMod 5) :
    ¬ Equi (fun r : Fin 5 => ((Auto.E124.filter (fun w => (stat δ a f w).val = r)).length : ℤ)) :=
  auto4_of_check check_all δ a f

end Crank.K125.AutoK4
