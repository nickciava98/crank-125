import Mathlib
import L15.Final2
import L15Fast2
import L15.FftIP
/-! # L15: the fast tables and counts of `L15Fast2` are equal to `tables25` and `cntOK`

So a group certificate can be checked with `cert25cntF` (compiled in `L15Fast2`) and used as `cert25cnt`. -/
namespace L15
open Finset

theorem getD_map_toArray (a : Array (List ℕ)) (t : ℕ) : (a.map List.toArray).getD t #[] = (a.getD t []).toArray := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[t]? <;> rfl

theorem res25_getD (v : Array ℤ) (k : ℕ) : (res25 v).getD k 0 = r25 v k := by
  simp only [res25, r25, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases v[k]? <;> rfl

theorem toArray_getD (l : List ℕ) (k : ℕ) : l.toArray.getD k 0 = l.getD k 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem ix12F_eq (dd : List ℕ) (v : Array ℤ) : ix12F dd.toArray (res25 v) = ix12 dd v := by
  simp only [ix12F, ix12, List.foldr_toArray]
  congr 1
  funext k a
  rw [res25_getD]
  simp only [r25, r5]
  omega

theorem dot25F_eq (L : List ℕ) (v : Array ℤ) : dot25F L.toArray (res25 v) = dotL25 L v := by
  simp only [dot25F, dotL25, toArray_getD, res25_getD]

theorem tables25F_eq (n : ℕ) (Ls dds : Array (List ℕ)) :
    tables25F n (Ls.map List.toArray) (dds.map List.toArray) = tables25 n Ls dds := by
  simp only [tables25F, tables25, Array.size_map, getD_map_toArray, ix12F_eq, dot25F_eq]

theorem foldl_dot_modEq (c : List ℕ) (v : Array ℤ) : ∀ (l : List ℕ) (a : ℕ) (b : ℤ), (a : ℤ) ≡ b [ZMOD 25] →
    ((l.foldl (fun a k => a + c.toArray.getD k 0 * (res25 v).getD k 0) a : ℕ) : ℤ) ≡
      l.foldl (fun b k => b + (c.getD k 0 : ℤ) * v.getD k 0) b [ZMOD 25]
  | [], a, b, h => h
  | k :: l, a, b, h => by
    simp only [List.foldl_cons]
    apply foldl_dot_modEq c v l
    rw [toArray_getD, res25_getD]
    push_cast
    exact Int.ModEq.add h (Int.ModEq.mul_left _ (r25_modEq v k).symm)

theorem dot25F_dotC (c : List ℕ) (v : Array ℤ) : dot25F c.toArray (res25 v) = dotC c v := by
  have h := foldl_dot_modEq c v (List.range 15) 0 0 (by simp)
  simp only [dot25F, dotC]
  unfold Int.ModEq at h
  omega

theorem counts25F_eq (n : ℕ) (cands : Array (List ℕ)) :
    counts25F n (cands.map List.toArray) = counts25 n cands := by
  simp only [counts25F, counts25, Array.size_map, getD_map_toArray, dot25F_dotC]

theorem cntOKF_eq (n : ℕ) (cands : Array (List ℕ)) : cntOKF n cands = cntOK n cands := by
  unfold cntOKF
  split
  · rename_i h
    simp [cntOK, h]
  · rw [counts25F_eq]; rfl

/-- `cert25cnt` with the fast tables and counts. -/
def cert25cntF (n : ℕ) (Lg ddg : Array (List ℕ)) : Bool :=
  let T := tables25F n (Lg.map List.toArray) (ddg.map List.toArray)
  let Zs : List (ℕ × ℕ) := (List.range Lg.size).flatMap fun t =>
    (zerosOf (fftSafe Qp wp5 12 (T.getD t #[]))).map fun b => (t, b)
  cntOKF n (Zs.map (candOf Lg ddg)).toArray

theorem cert25cntF_eq (n : ℕ) (Lg ddg : Array (List ℕ)) : cert25cntF n Lg ddg = cert25cnt n Lg ddg := by
  simp only [cert25cntF, cert25cnt, tables25F_eq, cntOKF_eq,
    fftSafe_eq Qp w5 (by decide) wp5 wp5_spec w5_pow5]

end L15
