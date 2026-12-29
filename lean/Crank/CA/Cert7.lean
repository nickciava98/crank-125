import Crank.CA.Reduce
/-! Certificati finiti del Teorema CA per `t = 7` (`z = 8`), controllati con `native_decide`. -/
namespace Crank.CA

theorem cert1_7 : chk1 8 7 2 = true := by native_decide
theorem certC0_7 : chkC0 8 7 true = true := by native_decide
theorem certC1_7 : chkC1 8 7 = true := by native_decide
theorem certD_7 : chkD 8 7 = true := by native_decide

end Crank.CA
