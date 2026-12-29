import GFast.Defs
/-! # Theorem G at n = 99: part 0 of the certificate (level-1 zeros 0..14) -/
namespace GT
theorem gpart99_0 : GF.part 99 268430251 156922081 268429751 261173060 15 0 = true := by native_decide
end GT
