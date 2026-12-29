import L15Fast.Lev5
/-! # L15: level 25 — for a line `L̄` (lifted to `L` with entries `0..4`), the tables of `g^(5·(L·S mod 25))` over the
12 coordinates `dd` that are not fixed by the reduction modulo `⟨L̄, u₁, u₂⟩`. -/
namespace L15

def g5 : Nat := g125 ^ 5 % Qp
def wp25 : Array Nat := (Array.range 25).map (fun e => g125 ^ (5 * e) % Qp)

/-- Residue mod 25 of statistic `k`. -/
@[inline] def r25 (v : Array Int) (k : Nat) : Nat := ((v.getD k 0) % 25).toNat

/-- `L · S mod 25`, for `L` given as the list of its 15 entries. -/
def dotL25 (L : List Nat) (v : Array Int) : Nat :=
  ((List.range 15).foldl (fun a k => a + L.getD k 0 * r25 v k) 0) % 25

/-- The `K = Ls.size` level-25 tables of the partitions of `n`: line `t` has lift `Ls[t]` and DFT coordinates `dds[t]`. -/
def tables25 (n : Nat) (Ls dds : Array (List Nat)) : Array (Array Nat) :=
  let acc0 : Array (Array Nat) := Array.replicate Ls.size (Array.replicate (5 ^ 12) 0)
  foldGen step (fun s ys acc =>
    let v := vec s ys
    bumpAll Qp (fun t => ix12 (dds.getD t []) v) (fun t => wp25.getD (dotL25 (Ls.getD t []) v) 0) acc Ls.size)
    n n n st0 [] acc0

def u1N : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 3, 1, 0, 0]
def u2N : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 2, 0, 1, 0]

/-- The solution `(τ, α, β)` of `τ L̄ + α u₁ + β u₂ ≡ x` on the coordinates `js`, by the matrix `M`. -/
def solve3 (M : List (List Nat)) (x : List Nat) : Nat × Nat × Nat :=
  let row (i : Nat) := ((M.getD i []).zipWith (· * ·) x).sum % 5
  (row 0, row 1, row 2)

/-- Validity of the data of a line: `L` with entries `< 5`; `js` (3) and `dd` (12) partition the 15 coordinates;
`M` solves the system on `js` for every right-hand side. -/
def lineOK (L js dd : List Nat) (M : List (List Nat)) : Bool :=
  L.length == 15 && L.all (· < 5) && js.length == 3 && dd.length == 12 && dd.all (· < 15) && js.all (· < 15) &&
  dd.Nodup && (List.range 15).all (fun k => (js.contains k) != (dd.contains k)) &&
  (List.range 125).all fun c =>
    let x := [c % 5, c / 5 % 5, c / 25]
    let (τ, α, β) := solve3 M x
    (List.range 3).all fun i =>
      let j := js.getD i 0
      (τ * L.getD j 0 + α * u1N.getD j 0 + β * u2N.getD j 0) % 5 == x.getD i 0

end L15
