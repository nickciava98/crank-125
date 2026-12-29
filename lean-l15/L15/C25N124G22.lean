import L15.Fast25c
import L15.Data124
/-! # L15 at n = 124: level 25 and exact counts for the lines 88..91 (`native_decide`, DFT without copies) -/
namespace L15

theorem c25N124G22 : cert25cnt 124 (Ls124.extract 88 92) (dds124.extract 88 92) = true := by
  rw [← cert25cntG_eq, ← cert25cntH_eq]; native_decide

end L15
