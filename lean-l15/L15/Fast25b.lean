import Mathlib
import L15.Fast5
/-! # L15: `cert25cntG` (fast tables, tables taken out for the in-place DFT, zeros by a loop) equals `cert25cnt` -/
namespace L15

theorem zerosLoop_eq (T : Array ℕ) : ∀ i acc, zerosLoop T i acc = (List.range i).filter (fun b => T.getD b 0 == 0) ++ acc
  | 0, acc => by simp [zerosLoop]
  | i + 1, acc => by
    rw [zerosLoop, zerosLoop_eq T i, List.range_succ, List.filter_append]
    split <;> simp_all

theorem zerosOfF_eq (T : Array ℕ) : zerosOfF T = zerosOf T := by
  simp [zerosOfF, zerosOf, zerosLoop_eq]

theorem getD_set_ne (T : Array (Array ℕ)) (t t' : ℕ) (h : t < T.size) (hne : t ≠ t') :
    (T.set t #[] h).getD t' #[] = T.getD t' #[] := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set_ne h hne]

theorem fftZeros_eq (K : ℕ) (T0 : Array (Array ℕ)) (hK : K ≤ T0.size) :
    ∀ m t (T : Array (Array ℕ)), K - t = m → T.size = T0.size → (∀ t', t ≤ t' → T.getD t' #[] = T0.getD t' #[]) →
      fftZeros K t T = (List.range' t (K - t)).flatMap
        (fun t => (zerosOf (fft Qp wp5 12 (T0.getD t #[]))).map fun b => (t, b))
  | 0, t, T, hm, _, _ => by
    rw [fftZeros, dif_neg (by omega), show K - t = 0 by omega]; rfl
  | m + 1, t, T, hm, hsz, hT => by
    have ht : t < K ∧ t < T.size := by omega
    rw [fftZeros, dif_pos ht]
    simp only [Array.swapAt_def]
    rw [show K - t = (K - (t + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons,
      fftZeros_eq K T0 hK m (t + 1) _ (by omega) (by simp [hsz]) (fun t' ht' => by
        rw [getD_set_ne T t t' ht.2 (by omega)]; exact hT t' (by omega)),
      zerosOfF_eq, fftSafe_eq Qp w5 (by decide) wp5 wp5_spec w5_pow5]
    have h0 := hT t le_rfl
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht.2, Option.getD_some] at h0
    rw [h0, Array.getD_eq_getD_getElem?]

theorem size_foldl_stepT {β : Type} (Q K : ℕ) (ix wt : β → ℕ → ℕ) :
    ∀ (L : List β) (acc : Array (Array ℕ)), (L.foldl (stepT Q K ix wt) acc).size = acc.size
  | [], _ => rfl
  | a :: L, acc => by rw [List.foldl_cons, size_foldl_stepT Q K ix wt L, size_stepT]

theorem size_tables25 (n : ℕ) (Ls dds : Array (List ℕ)) : (tables25 n Ls dds).size = Ls.size := by
  rw [tables25_eq, size_foldl_stepT]; simp

theorem tables25G_eq (n : ℕ) (Ls dds : Array (Array ℕ)) : tables25G n (5 ^ 12) Ls dds = tables25F n Ls dds := rfl

/-- `cert25cnt` with the fast tables, the in-place DFT on tables taken out of the array, and zeros by a loop. -/
def cert25cntG (n : ℕ) (Lg ddg : Array (List ℕ)) : Bool :=
  let T := tables25G n (5 ^ 12) (Lg.map List.toArray) (ddg.map List.toArray)
  cntOKF n ((fftZeros Lg.size 0 T).map (candOf Lg ddg)).toArray

theorem cert25cntG_eq (n : ℕ) (Lg ddg : Array (List ℕ)) : cert25cntG n Lg ddg = cert25cnt n Lg ddg := by
  simp only [cert25cntG, cert25cnt, tables25G_eq, tables25F_eq, cntOKF_eq]
  have hs := size_tables25 n Lg ddg
  rw [fftZeros_eq Lg.size (tables25 n Lg ddg) (le_of_eq hs.symm) _ 0 _ rfl rfl (fun _ _ => rfl),
    Nat.sub_zero, ← List.range_eq_range']

end L15
