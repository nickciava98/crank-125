import L15Fast.Lev5
/-! # Exact counts of `c · S mod 25` for a list of candidate vectors `c` -/
namespace L15

def dotC (c : List Nat) (v : Array Int) : Nat :=
  (((List.range 15).foldl (fun acc k => acc + (c.getD k 0 : Int) * v.getD k 0) 0) % 25).toNat

def counts25 (n : Nat) (cands : Array (List Nat)) : Array (Array Nat) :=
  foldGen step (fun s ys acc =>
    let v := vec s ys
    bumpAll Qp (fun t => dotC (cands.getD t []) v) (fun _ => 1) acc cands.size) n n n st0 []
    (Array.replicate cands.size (Array.replicate 25 0))

/-- Every candidate has two residues mod 25 with different counts. -/
def cntOK (n : Nat) (cands : Array (List Nat)) : Bool :=
  let T := counts25 n cands
  (List.range cands.size).all fun t => (List.range 25).any fun y => (T.getD t #[]).getD y 0 != (T.getD t #[]).getD 0 0

end L15
