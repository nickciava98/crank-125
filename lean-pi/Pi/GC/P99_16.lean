import GFast.Defs
/-! # Theorem G at n = 99: part 16 of the certificate (level-1 zeros 240..254) -/
namespace GT
theorem gpart99_16 : GF.part 99 268430251 156922081 268429751 261173060 15 16 = true := by native_decide
end GT
