import L15.Fast25b
import L15.Data124
/-! # L15 at n = 124: level 25 and exact counts for the lines 0..3 (`native_decide`) -/
namespace L15

theorem c25N124G0 : cert25cnt 124 (Ls124.extract 0 4) (dds124.extract 0 4) = true := by
  rw [← cert25cntG_eq]; native_decide

end L15
