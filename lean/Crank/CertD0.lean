import Crank.Sig
/-! Certificato della classe D (preprint §4.5), contesti 0..4: `native_decide` sul riquadro [0,36]^4. -/
namespace Crank

theorem boxD0 : chkDc ((ctxs.drop 0).take 5) 37 = true := by native_decide

end Crank
