import GFast.Defs
/-! # Theorem G at n = 99: part 9 of the certificate (level-1 zeros 135..149) -/
namespace GT
theorem gpart99_9 : GF.part 99 268430251 156922081 268429751 261173060 15 9 = true := by native_decide
end GT
