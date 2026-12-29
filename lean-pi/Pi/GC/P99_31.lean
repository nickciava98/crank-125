import GFast.Defs
/-! # Theorem G at n = 99: part 31 of the certificate (level-1 zeros 465..479) -/
namespace GT
theorem gpart99_31 : GF.part 99 268430251 156922081 268429751 261173060 15 31 = true := by native_decide
end GT
