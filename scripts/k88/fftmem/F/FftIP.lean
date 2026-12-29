import F.Fft
/-! # L15: the `D`-dimensional DFT of size 5 in place, one axis at a time (correctness in `L15.FftIP`) -/
namespace L15

/-- Group `m` of axis stride `s`: its first index (digit of `s` equal to 0). -/
@[inline] def gbase (s m : Nat) : Nat := m / s * (5 * s) + m % s

/-- Entry `b` of the 5-point DFT of `(a₀, …, a₄)`: `Σ_j a_j w^(b j)`. -/
@[inline] def dft5 (Q : Nat) (wp : Array Nat) (b a0 a1 a2 a3 a4 : Nat) : Nat :=
  (a0 + wp.getD (b % 5) 0 * a1 + wp.getD (2 * b % 5) 0 * a2 + wp.getD (3 * b % 5) 0 * a3 +
    wp.getD (4 * b % 5) 0 * a4) % Q

/-- The 5-point DFT on the group with first index `i` and stride `s`. -/
@[inline] def grp5 (Q : Nat) (wp : Array Nat) (s i : Nat) (H : Array Nat) : Array Nat :=
  let a0 := H.getD i 0
  let a1 := H.getD (i + s) 0
  let a2 := H.getD (i + 2 * s) 0
  let a3 := H.getD (i + 3 * s) 0
  let a4 := H.getD (i + 4 * s) 0
  ((((H.setIfInBounds i (dft5 Q wp 0 a0 a1 a2 a3 a4)).setIfInBounds (i + s) (dft5 Q wp 1 a0 a1 a2 a3 a4)).setIfInBounds
    (i + 2 * s) (dft5 Q wp 2 a0 a1 a2 a3 a4)).setIfInBounds (i + 3 * s) (dft5 Q wp 3 a0 a1 a2 a3 a4)).setIfInBounds
    (i + 4 * s) (dft5 Q wp 4 a0 a1 a2 a3 a4)

/-- Groups `m, m + 1, …, m + c − 1` of the axis with stride `s`. -/
def axisLoop (Q : Nat) (wp : Array Nat) (s : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, H => H
  | c + 1, m, H => axisLoop Q wp s c (m + 1) (grp5 Q wp s (gbase s m) H)

/-- The axes `0, …, D − 1` (`5^D` entries, `5^(D−1)` groups per axis). -/
def fftIPgo (Q : Nat) (wp : Array Nat) (D : Nat) : Nat → Array Nat → Array Nat
  | 0, H => H
  | k + 1, H => axisLoop Q wp (5 ^ (D - (k + 1))) (5 ^ (D - 1)) 0 (fftIPgo Q wp D k H)

/-- The DFT in place; entries reduced mod `Q` first. -/
def fftIP (Q : Nat) (wp : Array Nat) (D : Nat) (H : Array Nat) : Array Nat :=
  fftIPgo Q wp D D (H.map (· % Q))

/-- `fftIP` on a table of the right size, `fft` otherwise (so that it equals `fft` without hypotheses). -/
def fftSafe (Q : Nat) (wp : Array Nat) (D : Nat) (H : Array Nat) : Array Nat :=
  if H.size = 5 ^ D then fftIP Q wp D H else fft Q wp D H

end L15

namespace L15

/-- The axes `k, k + 1, …, k + c − 1` of `fftIPgo`, as a tail loop (the table is passed on, never shared). -/
def fftIPloop (Q : Nat) (wp : Array Nat) (D : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, H => H
  | c + 1, k, H => fftIPloop Q wp D c (k + 1) (axisLoop Q wp (5 ^ (D - (k + 1))) (5 ^ (D - 1)) 0 H)

end L15
