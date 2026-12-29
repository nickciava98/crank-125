import L15Fast2
/-! # L15: faster level-5 tables (same values as `tables5 n dd [0, 1, 2] cs`; equality in `L15.Fast5`) -/
namespace L15

/-- Weight of a chunk `c` from the residues mod 5 `r0, r1, r2` of the coordinates `0, 1, 2`. -/
@[inline] def wt3F (c : Array Nat) (r0 r1 r2 : Nat) : Nat :=
  wp5.getD ((c.getD 0 0 * r0 + c.getD 1 0 * r1 + c.getD 2 0 * r2) % 5) 0

def tables5F (n : Nat) (dd : Array Nat) (cs : Array (Array Nat)) : Array (Array Nat) :=
  let acc0 : Array (Array Nat) := Array.replicate cs.size (Array.replicate (5 ^ dd.size) 0)
  foldGen step (fun s ys acc =>
    let r := res25 (vec s ys)
    let x := ix12F dd r
    let r0 := r.getD 0 0 % 5
    let r1 := r.getD 1 0 % 5
    let r2 := r.getD 2 0 % 5
    bumpAll Qp (fun _ => x) (fun t => wt3F (cs.getD t #[]) r0 r1 r2) acc cs.size) n n n st0 [] acc0

end L15
