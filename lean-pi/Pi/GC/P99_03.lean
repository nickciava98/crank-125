import GFast.Defs
/-! # Theorem G at n = 99: part 3 of the certificate (level-1 zeros 45..59) -/
namespace GT
theorem gpart99_3 : GF.part 99 268430251 156922081 268429751 261173060 15 3 = true := by native_decide
end GT
