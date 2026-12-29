import L15Fast2
/-! # L15: the zeros of the level-25 DFTs of a group, without copies (equality in `L15.Fast25b`)

Each table is taken out of the array (`swapAt`), so the in-place DFT works on the only reference; the zeros are
collected by a loop instead of filtering `List.range (5^12)`. -/
namespace L15

/-- `tables25F` with the table size `N` as a parameter (so the empty table is not a closed term kept for the whole
run; `tables25G n (5 ^ 12) = tables25F n`). -/
def tables25G (n N : Nat) (Ls dds : Array (Array Nat)) : Array (Array Nat) :=
  let acc0 : Array (Array Nat) := Array.replicate Ls.size (Array.replicate N 0)
  foldGen step (fun s ys acc =>
    let r := res25 (vec s ys)
    bumpAll Qp (fun t => ix12F (dds.getD t #[]) r) (fun t => wp25.getD (dot25F (Ls.getD t #[]) r) 0) acc Ls.size)
    n n n st0 [] acc0

/-- `b < i` with `T[b] = 0`, in increasing order, followed by `acc`. -/
def zerosLoop (T : Array Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | i + 1, acc => zerosLoop T i (if T.getD i 0 == 0 then i :: acc else acc)

def zerosOfF (T : Array Nat) : List Nat := zerosLoop T T.size []

/-- The zeros `(t, b)` of the DFTs of the tables `t, t + 1, …, K − 1`, taking each table out of `T`. -/
def fftZeros (K : Nat) (t : Nat) (T : Array (Array Nat)) : List (Nat × Nat) :=
  if h : t < K ∧ t < T.size then
    match T.swapAt t #[] h.2 with
    | (H, T') => (zerosOfF (fftSafe Qp wp5 12 H)).map (fun b => (t, b)) ++ fftZeros K (t + 1) T'
  else []
termination_by K - t

end L15
