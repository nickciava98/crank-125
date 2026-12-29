import L15Fast.Gen
import L15Fast.Stats
import L15Fast.Table
import L15Fast.Fft
/-! # L15: level 5 — weighted tables over 12 coordinates and their DFT -/
namespace L15

def Qp : Nat := 1073740501
def g125 : Nat := 884713899
def w5 : Nat := g125 ^ 25 % Qp
def wp5 : Array Nat := #[1, w5, w5 ^ 2 % Qp, w5 ^ 3 % Qp, w5 ^ 4 % Qp]

/-- Residue mod 5 of statistic `k`. -/
@[inline] def r5 (v : Array Int) (k : Nat) : Nat := ((v.getD k 0) % 5).toNat

/-- Index of the 12 coordinates `dd` (digit `k` = coordinate `dd[k]`). -/
def ix12 (dd : List Nat) (v : Array Int) : Nat := dd.foldr (fun k a => r5 v k + 5 * a) 0

/-- Weight of table `t`: `w^(c_t · (S_j0, S_j1, S_j2) mod 5)`. -/
def wt3 (js : List Nat) (cs : Array (List Nat)) (v : Array Int) (t : Nat) : Nat :=
  let c := cs.getD t []
  wp5.getD (((List.zipWith (fun j x => x * r5 v j) js c).sum) % 5) 0

/-- The `K = cs.size` tables of the partitions of `n`. -/
def tables5 (n : Nat) (dd js : List Nat) (cs : Array (List Nat)) : Array (Array Nat) :=
  let N := 5 ^ dd.length
  let acc0 : Array (Array Nat) := Array.replicate cs.size (Array.replicate N 0)
  foldGen step (fun s ys acc =>
    let v := vec s ys
    let x := ix12 dd v
    bumpAll Qp (fun _ => x) (wt3 js cs v) acc cs.size) n n n st0 [] acc0

/-- Indices `b < 5^D` with `T[b] = 0`. -/
def zerosOf (T : Array Nat) : List Nat :=
  (List.range T.size).filter (fun b => T.getD b 0 == 0)

/-- The relations `u₁·S ≡ 2`, `u₂·S ≡ 2 (mod 5)` on one partition. -/
def relv (v : Array Int) : Bool :=
  (r5 v 8 + 2 * r5 v 9 + r5 v 10 + 3 * r5 v 11 + r5 v 12) % 5 == 2 &&
  (3 * r5 v 8 + r5 v 9 + 2 * r5 v 10 + 2 * r5 v 11 + r5 v 13) % 5 == 2

/-- The relations on all the partitions of `n`. -/
def relOK (n : Nat) : Bool := foldGen step (fun s ys acc => acc && relv (vec s ys)) n n n st0 [] true

/-- The 32 chunks of the coordinates `0, 1, 2` (`scripts/k13/chunks5.txt`): `0` and the 31 projective points. -/
def cs5 : Array (List Nat) := #[[0,0,0], [0,0,1], [0,1,0], [0,1,1], [0,1,2], [0,1,3], [0,1,4], [1,0,0], [1,0,1],
  [1,0,2], [1,0,3], [1,0,4], [1,1,0], [1,1,1], [1,1,2], [1,1,3], [1,1,4], [1,2,0], [1,2,1], [1,2,2], [1,2,3], [1,2,4],
  [1,3,0], [1,3,1], [1,3,2], [1,3,3], [1,3,4], [1,4,0], [1,4,1], [1,4,2], [1,4,3], [1,4,4]]

def dd5' : List Nat := [3, 4, 5, 6, 7, 8, 9, 10, 11, 14]

/-- **The level-5 certificate**: every entry of the 32 DFTs is nonzero, except the listed `(chunk, b)`. -/
def cert5 (n : Nat) (Z : List (Nat × Nat)) : Bool :=
  let tabs := tables5 n dd5' [0, 1, 2] cs5
  (List.range 32).all fun t =>
    let T := fft Qp wp5 10 (tabs.getD t #[])
    (List.range (5 ^ 10)).all fun b => T.getD b 0 != 0 || Z.contains (t, b)

/-- The zeros of the 32 DFTs (to be listed in `cert5`). -/
def zeros5 (n : Nat) : List (Nat × Nat) :=
  let tabs := tables5 n dd5' [0, 1, 2] cs5
  (List.range 32).flatMap fun t => (zerosOf (fft Qp wp5 10 (tabs.getD t #[]))).map (fun b => (t, b))

end L15
