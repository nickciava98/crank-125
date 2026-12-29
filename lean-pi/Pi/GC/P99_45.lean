import GFast.Defs
/-! # Theorem G at n = 99: part 45 of the certificate (level-1 zeros 675..689) -/
namespace GT
theorem gpart99_45 : GF.part 99 268430251 156922081 268429751 261173060 15 45 = true := by native_decide
end GT
