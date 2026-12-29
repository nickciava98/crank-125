import GFast.Defs
/-! # Theorem G at n = 99: part 15 of the certificate (level-1 zeros 225..239) -/
namespace GT
theorem gpart99_15 : GF.part 99 268430251 156922081 268429751 261173060 15 15 = true := by native_decide
end GT
