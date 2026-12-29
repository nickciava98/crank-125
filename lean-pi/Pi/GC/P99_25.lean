import GFast.Defs
/-! # Theorem G at n = 99: part 25 of the certificate (level-1 zeros 375..389) -/
namespace GT
theorem gpart99_25 : GF.part 99 268430251 156922081 268429751 261173060 15 25 = true := by native_decide
end GT
