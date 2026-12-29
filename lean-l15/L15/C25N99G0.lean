import L15.Final2
import L15.Data99
/-! # L15 at n = 99: level 25 and exact counts for the lines 0..3 (`native_decide`) -/
namespace L15

theorem c25N99G0 : cert25cnt 99 (Ls99.extract 0 4) (dds99.extract 0 4) = true := by
  native_decide

end L15
