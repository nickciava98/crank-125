import Crank.Sig
/-! Certificato della classe D (preprint §4.5), contesti 5..9: `native_decide` sul riquadro [0,36]^4. -/
namespace Crank

theorem boxD1 : chkDc ((ctxs.drop 5).take 5) 37 = true := by native_decide

end Crank
