import L15Fast.Count
import L15Fast.Lev25
/-! # L15: faster level-25 tables and counts (same values as `tables25`, `cntOK`; equality proved in `L15.Fast25`)

The residues mod 25 of the fifteen statistics are computed once per partition, and the lines are arrays. -/
namespace L15

/-- Residues mod 25 of the fifteen statistics. -/
@[inline] def res25 (v : Array Int) : Array Nat := v.map fun x => (x % 25).toNat

/-- `ix12` from the residues mod 25. -/
@[inline] def ix12F (dd : Array Nat) (r : Array Nat) : Nat := dd.foldr (fun k a => r.getD k 0 % 5 + 5 * a) 0

/-- `Σ_k L_k r_k mod 25`. -/
@[inline] def dot25F (L : Array Nat) (r : Array Nat) : Nat :=
  ((List.range 15).foldl (fun a k => a + L.getD k 0 * r.getD k 0) 0) % 25

def tables25F (n : Nat) (Ls dds : Array (Array Nat)) : Array (Array Nat) :=
  let acc0 : Array (Array Nat) := Array.replicate Ls.size (Array.replicate (5 ^ 12) 0)
  foldGen step (fun s ys acc =>
    let r := res25 (vec s ys)
    bumpAll Qp (fun t => ix12F (dds.getD t #[]) r) (fun t => wp25.getD (dot25F (Ls.getD t #[]) r) 0) acc Ls.size)
    n n n st0 [] acc0

def counts25F (n : Nat) (cands : Array (Array Nat)) : Array (Array Nat) :=
  foldGen step (fun s ys acc =>
    let r := res25 (vec s ys)
    bumpAll Qp (fun t => dot25F (cands.getD t #[]) r) (fun _ => 1) acc cands.size) n n n st0 []
    (Array.replicate cands.size (Array.replicate 25 0))

def cntOKF (n : Nat) (cands : Array (List Nat)) : Bool :=
  if cands.size = 0 then true else
  let T := counts25F n (cands.map List.toArray)
  (List.range cands.size).all fun t => (List.range 25).any fun y => (T.getD t #[]).getD y 0 != (T.getD t #[]).getD 0 0

end L15
