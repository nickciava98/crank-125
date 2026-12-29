import GFast.Defs
/-! # Theorem G at n = 99: part 13 of the certificate (level-1 zeros 195..209) -/
namespace GT
theorem gpart99_13 : GF.part 99 268430251 156922081 268429751 261173060 15 13 = true := by native_decide
end GT
