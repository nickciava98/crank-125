import GFast.Defs
/-! # Theorem G at n = 99: part 8 of the certificate (level-1 zeros 120..134) -/
namespace GT
theorem gpart99_8 : GF.part 99 268430251 156922081 268429751 261173060 15 8 = true := by native_decide
end GT
