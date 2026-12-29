import L15.Fast25
import L15.Data99
/-! # L15 at n = 99: level 25 and exact counts for the lines 12..15 (`native_decide`) -/
namespace L15

theorem c25N99G3 : cert25cnt 99 (Ls99.extract 12 16) (dds99.extract 12 16) = true := by
  rw [← cert25cntF_eq]; native_decide

end L15
