import L15.Fast25b
import L15.Data99
/-! # L15 at n = 99: level 25 and exact counts for the lines 60..63 (`native_decide`) -/
namespace L15

theorem c25N99G15 : cert25cnt 99 (Ls99.extract 60 64) (dds99.extract 60 64) = true := by
  rw [← cert25cntG_eq]; native_decide

end L15
