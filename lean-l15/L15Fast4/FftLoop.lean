import L15Fast3
/-! # L15: the in-place DFT as a tail loop over the axes (equal to `fftIPgo`; no copy of the table)

`fftIPgo` keeps a second reference to the table across its recursion, so the first write copies the whole table
(2 GB at `5^12`). `fftIPloop` passes the table on and never shares it; `fftIPloop_eq` proves the two equal, and
`fftZeros2` (with `fftSafe2`) equals `fftZeros`. -/
namespace L15

/-- The axes `k, k + 1, …, k + c − 1` of `fftIPgo`, as a tail loop. -/
def fftIPloop (Q : Nat) (wp : Array Nat) (D : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, H => H
  | c + 1, k, H => fftIPloop Q wp D c (k + 1) (axisLoop Q wp (5 ^ (D - (k + 1))) (5 ^ (D - 1)) 0 H)

theorem fftIPloop_eq (Q : Nat) (wp : Array Nat) (D : Nat) :
    ∀ c k H, fftIPloop Q wp D c k (fftIPgo Q wp D k H) = fftIPgo Q wp D (k + c) H
  | 0, _, _ => rfl
  | c + 1, k, H => by
    show fftIPloop Q wp D c (k + 1) (fftIPgo Q wp D (k + 1) H) = _
    rw [fftIPloop_eq Q wp D c (k + 1) H, show k + 1 + c = k + (c + 1) by omega]

def fftIP2 (Q : Nat) (wp : Array Nat) (D : Nat) (H : Array Nat) : Array Nat :=
  fftIPloop Q wp D D 0 (H.map (· % Q))

theorem fftIP2_eq (Q : Nat) (wp : Array Nat) (D : Nat) (H : Array Nat) : fftIP2 Q wp D H = fftIP Q wp D H := by
  have h := fftIPloop_eq Q wp D D 0 (H.map (· % Q))
  rw [Nat.zero_add] at h
  exact h

def fftSafe2 (Q : Nat) (wp : Array Nat) (D : Nat) (H : Array Nat) : Array Nat :=
  if H.size = 5 ^ D then fftIP2 Q wp D H else fft Q wp D H

theorem fftSafe2_eq (Q : Nat) (wp : Array Nat) (D : Nat) (H : Array Nat) : fftSafe2 Q wp D H = fftSafe Q wp D H := by
  unfold fftSafe2 fftSafe
  rw [fftIP2_eq]

/-- `fftZeros` with `fftSafe2`. -/
def fftZeros2 (K : Nat) (t : Nat) (T : Array (Array Nat)) : List (Nat × Nat) :=
  if h : t < K ∧ t < T.size then
    match T.swapAt t #[] h.2 with
    | (H, T') => (zerosOfF (fftSafe2 Qp wp5 12 H)).map (fun b => (t, b)) ++ fftZeros2 K (t + 1) T'
  else []
termination_by K - t

theorem fftZeros2_eq (K : Nat) : ∀ m t (T : Array (Array Nat)), K - t = m → fftZeros2 K t T = fftZeros K t T
  | 0, t, T, hm => by
    rw [fftZeros2, fftZeros, dif_neg (by omega), dif_neg (by omega)]
  | m + 1, t, T, hm => by
    rw [fftZeros2, fftZeros]
    by_cases ht : t < K ∧ t < T.size
    · rw [dif_pos ht, dif_pos ht]
      split
      next H T' heq =>
        rw [fftSafe2_eq, fftZeros2_eq K m (t + 1) T' (by omega), heq]
    · rw [dif_neg ht, dif_neg ht]

end L15
