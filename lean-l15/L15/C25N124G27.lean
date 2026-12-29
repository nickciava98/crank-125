import L15.Fast25c
import L15.Data124
/-! # L15 at n = 124: level 25 and exact counts for the lines 108..111 (`native_decide`, DFT without copies) -/
namespace L15

theorem c25N124G27 : cert25cnt 124 (Ls124.extract 108 112) (dds124.extract 108 112) = true := by
  rw [← cert25cntG_eq, ← cert25cntH_eq]; native_decide

end L15
