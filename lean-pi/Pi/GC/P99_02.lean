import GFast.Defs
/-! # Theorem G at n = 99: part 2 of the certificate (level-1 zeros 30..44) -/
namespace GT
theorem gpart99_2 : GF.part 99 268430251 156922081 268429751 261173060 15 2 = true := by native_decide
end GT
