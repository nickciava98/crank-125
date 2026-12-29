import GFast.Defs
/-! # Theorem G at n = 99: part 32 of the certificate (level-1 zeros 480..494) -/
namespace GT
theorem gpart99_32 : GF.part 99 268430251 156922081 268429751 261173060 15 32 = true := by native_decide
end GT
