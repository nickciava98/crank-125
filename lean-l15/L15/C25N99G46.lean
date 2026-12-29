import L15.Fast25b
import L15.Data99
/-! # L15 at n = 99: level 25 and exact counts for the lines 184..187 (`native_decide`) -/
namespace L15

theorem c25N99G46 : cert25cnt 99 (Ls99.extract 184 188) (dds99.extract 184 188) = true := by
  rw [← cert25cntG_eq]; native_decide

end L15
