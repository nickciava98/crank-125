import GFast.Defs
/-! # Theorem G at n = 99: part 17 of the certificate (level-1 zeros 255..269) -/
namespace GT
theorem gpart99_17 : GF.part 99 268430251 156922081 268429751 261173060 15 17 = true := by native_decide
end GT
