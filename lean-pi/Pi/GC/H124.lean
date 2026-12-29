import GFast.Defs
/-! # Theorem G at n = 124: 723 level-1 zeros (so 49 parts of 15 cover them) and `T(0) ≠ 0` -/
namespace GT
theorem ghead124 : GF.head 124 268430251 156922081 = (723, true) := by native_decide
end GT
