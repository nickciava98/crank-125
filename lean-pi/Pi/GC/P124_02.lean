import GFast.Defs
/-! # Theorem G at n = 124: part 2 of the certificate (level-1 zeros 30..44) -/
namespace GT
theorem gpart124_2 : GF.part 124 268430251 156922081 268429751 261173060 15 2 = true := by native_decide
end GT
