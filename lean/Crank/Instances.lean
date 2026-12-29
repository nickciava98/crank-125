import Crank.Defs
/-!
Istanze finite del Teorema CC: validità per k = 1, 2 con `decide +kernel` (kernel), classi e k = 3, 4 con
`native_decide` (compilatore: un assioma per prova).
Non servono Atkin–Swinnerton-Dyer: le classi si contano direttamente.
-/
namespace Crank

theorem valid_k1 : allValid 1 = true := by decide +kernel
theorem valid_k2 : allValid 2 = true := by decide +kernel
theorem valid_k3 : allValid 3 = true := by native_decide
theorem valid_k4 : allValid 4 = true := by native_decide

theorem classes_k1 : classes 1 = List.replicate 5 5 := by native_decide
theorem classes_k2 : classes 2 = List.replicate 5 95 := by native_decide
theorem classes_k3 : classes 3 = List.replicate 5 1255 := by native_decide
theorem classes_k4 : classes 4 = List.replicate 5 14690 := by native_decide

end Crank
