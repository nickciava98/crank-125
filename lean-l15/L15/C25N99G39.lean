import L15.Fast25b
import L15.Data99
/-! # L15 at n = 99: level 25 and exact counts for the lines 156..159 (`native_decide`) -/
namespace L15

theorem c25N99G39 : cert25cnt 99 (Ls99.extract 156 160) (dds99.extract 156 160) = true := by
  rw [← cert25cntG_eq]; native_decide

end L15
