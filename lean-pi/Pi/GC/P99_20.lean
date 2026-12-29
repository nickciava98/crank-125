import GFast.Defs
/-! # Theorem G at n = 99: part 20 of the certificate (level-1 zeros 300..314) -/
namespace GT
theorem gpart99_20 : GF.part 99 268430251 156922081 268429751 261173060 15 20 = true := by native_decide
end GT
