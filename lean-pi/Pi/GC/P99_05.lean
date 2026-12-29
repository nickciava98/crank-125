import GFast.Defs
/-! # Theorem G at n = 99: part 5 of the certificate (level-1 zeros 75..89) -/
namespace GT
theorem gpart99_5 : GF.part 99 268430251 156922081 268429751 261173060 15 5 = true := by native_decide
end GT
