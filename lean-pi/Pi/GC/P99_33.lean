import GFast.Defs
/-! # Theorem G at n = 99: part 33 of the certificate (level-1 zeros 495..509) -/
namespace GT
theorem gpart99_33 : GF.part 99 268430251 156922081 268429751 261173060 15 33 = true := by native_decide
end GT
