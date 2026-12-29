import GFast.Defs
/-! # Theorem G at n = 99: part 4 of the certificate (level-1 zeros 60..74) -/
namespace GT
theorem gpart99_4 : GF.part 99 268430251 156922081 268429751 261173060 15 4 = true := by native_decide
end GT
