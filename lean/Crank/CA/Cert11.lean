import Crank.CA.Reduce
/-! Certificati finiti del Teorema CA per `t = 11` (`z = 10`), controllati con `native_decide`. -/
namespace Crank.CA

theorem cert1_11 : chk1 10 11 1 = true := by native_decide
theorem certC0_11 : chkC0 10 11 false = true := by native_decide
theorem certC1_11 : chkC1 10 11 = true := by native_decide
theorem certD_11 : chkD 10 11 = true := by native_decide

end Crank.CA
