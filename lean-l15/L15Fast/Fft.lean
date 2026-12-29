/-! # L15: the `D`-dimensional DFT of size 5 mod `Q` (decimation on the lowest base-5 digit) -/
namespace L15

/-- The entries `j, j + 5, j + 10, …` of `H` (`M` of them). -/
def gather (H : Array Nat) (j M : Nat) : Array Nat := Array.ofFn (n := M) fun x => H.getD (j + 5 * x.val) 0

/-- Combine the five transforms of the decimated tables: entry `b = b₀ + 5b′` is `Σ_j w^(b₀ j) · T_j[b′]`. -/
@[inline] def comb (Q : Nat) (wp : Array Nat) (M : Nat) (T0 T1 T2 T3 T4 : Array Nat) : Array Nat :=
  Array.ofFn (n := 5 * M) fun b =>
    let b0 := b.val % 5
    let c := b.val / 5
    (wp.getD 0 0 * T0.getD c 0 + wp.getD (b0 % 5) 0 * T1.getD c 0 + wp.getD (2 * b0 % 5) 0 * T2.getD c 0 +
      wp.getD (3 * b0 % 5) 0 * T3.getD c 0 + wp.getD (4 * b0 % 5) 0 * T4.getD c 0) % Q

/-- `fft Q wp D H`: `T[b] = Σ_x H[x] w^(Σ_k b_k x_k) mod Q` over the `5^D` indices, with `wp[e] = w^e mod Q`. -/
def fft (Q : Nat) (wp : Array Nat) : Nat → Array Nat → Array Nat
  | 0, H => #[H.getD 0 0 % Q]
  | D + 1, H =>
    let M := 5 ^ D
    let T0 := fft Q wp D (gather H 0 M)
    let T1 := fft Q wp D (gather H 1 M)
    let T2 := fft Q wp D (gather H 2 M)
    let T3 := fft Q wp D (gather H 3 M)
    let T4 := fft Q wp D (gather H 4 M)
    comb Q wp M T0 T1 T2 T3 T4

end L15
