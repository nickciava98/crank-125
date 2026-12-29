import GFast.Defs
/-! # Theorem G at n = 99: part 21 of the certificate (level-1 zeros 315..329) -/
namespace GT
theorem gpart99_21 : GF.part 99 268430251 156922081 268429751 261173060 15 21 = true := by native_decide
end GT
