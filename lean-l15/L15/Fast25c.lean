import L15.Fast25b
import L15Fast4
/-! # L15: `cert25cntH` (the DFT as a tail loop, no copy of the table) equals `cert25cntG` -/
namespace L15

/-- `cert25cntG` with `fftZeros2`: the same check, with peak memory one table less. -/
def cert25cntH (n : ℕ) (Lg ddg : Array (List ℕ)) : Bool :=
  let T := tables25G n (5 ^ 12) (Lg.map List.toArray) (ddg.map List.toArray)
  cntOKF n ((fftZeros2 Lg.size 0 T).map (candOf Lg ddg)).toArray

theorem cert25cntH_eq (n : ℕ) (Lg ddg : Array (List ℕ)) : cert25cntH n Lg ddg = cert25cntG n Lg ddg := by
  simp only [cert25cntH, cert25cntG, fftZeros2_eq _ _ 0 _ rfl]

end L15
