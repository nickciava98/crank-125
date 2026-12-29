import GFast.Defs
/-! # Theorem G at n = 124: part 1 of the certificate (level-1 zeros 15..29) -/
namespace GT
theorem gpart124_1 : GF.part 124 268430251 156922081 268429751 261173060 15 1 = true := by native_decide
end GT
