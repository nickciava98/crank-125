import GFast.Defs
/-! # Theorem G at n = 99: part 23 of the certificate (level-1 zeros 345..359) -/
namespace GT
theorem gpart99_23 : GF.part 99 268430251 156922081 268429751 261173060 15 23 = true := by native_decide
end GT
