/-! # K125: the finite part of Theorem C125 (Sturm range), checked by `native_decide`

Group ring `ℤ[ℤ/5]`, elements as arrays of 5 integers; an element maps to `0` in `ℚ(ζ₅)` iff its 5 coefficients
are equal (the kernel of `ℤ[x]/(x⁵-1) → ℤ[ζ₅]` is `ℤ·(1+x+⋯+x⁴)`).

A 5-core is its charge vector `c ∈ ℤ⁵`, `∑ cᵢ = 0`, of size `|κ(c)| = (5/2)∑ cᵢ² + ∑ i cᵢ`, with second moment
`Q(c) = ∑ i² cᵢ mod 5`. For `α, j ∈ {1,…,4}`:
`A_α(s) = ∑_{|κ(c)|=s} [α Q(c)]`, `B_j(t) = ∑_{k ∣ t} ∑_v e_{k mod 5}(v) [j v]` (`5 ∤ t`, else `0`),
`V(M) = ∑_{a+b=5M+4} A_α(a) B_j(b)`, `W(K) = ∑_{M+L=K} V(M) a₅(L)` with `a₅(L)` the number of 5-cores of `L`.
Theorem C125 needs `W(K) ↦ 0` for `K ≡ 2,3,4 (mod 5)`; Sturm reduces it to `K ≤ 623`.
The charge box `|cᵢ| ≤ 36` (`i ≤ 3`) contains every core of size `≤ 3119 = 5·623+4`: see `box_covers`. -/
namespace Crank.K125.S125

abbrev G := Array Int

def gz : G := #[0, 0, 0, 0, 0]

def gadd (x y : G) : G := #[x[0]! + y[0]!, x[1]! + y[1]!, x[2]! + y[2]!, x[3]! + y[3]!, x[4]! + y[4]!]

/-- Product in `ℤ[ℤ/5]`. -/
def gmul (x y : G) : G :=
  let x0 := x[0]!; let x1 := x[1]!; let x2 := x[2]!; let x3 := x[3]!; let x4 := x[4]!
  let y0 := y[0]!; let y1 := y[1]!; let y2 := y[2]!; let y3 := y[3]!; let y4 := y[4]!
  #[x0*y0 + x1*y4 + x2*y3 + x3*y2 + x4*y1,
    x0*y1 + x1*y0 + x2*y4 + x3*y3 + x4*y2,
    x0*y2 + x1*y1 + x2*y0 + x3*y4 + x4*y3,
    x0*y3 + x1*y2 + x2*y1 + x3*y0 + x4*y4,
    x0*y4 + x1*y3 + x2*y2 + x3*y1 + x4*y0]

def gscale (n : Int) (x : G) : G := x.map (n * ·)

/-- `[u]`, the basis element of `u mod 5`. -/
def gbase (u : Int) : G := gz.set! (Int.toNat (u % 5)) 1

def gconst (x : G) : Bool := x.all (· == x[0]!)

def N : Nat := 3119
def R : Int := 36

/-- `cnt[s][u]`: number of 5-cores of size `s ≤ N` with `Q = u`, enumerated over the charge box. -/
def cnt : Array (Array Nat) := Id.run do
  let mut t : Array (Array Nat) := Array.replicate (N + 1) #[0, 0, 0, 0, 0]
  for i0 in [0:73] do
    for i1 in [0:73] do
      for i2 in [0:73] do
        for i3 in [0:73] do
          let c0 : Int := i0 - R
          let c1 : Int := i1 - R
          let c2 : Int := i2 - R
          let c3 : Int := i3 - R
          let c4 : Int := -(c0 + c1 + c2 + c3)
          let sq := c0*c0 + c1*c1 + c2*c2 + c3*c3 + c4*c4
          let s2 := 5 * sq + 2 * (c1 + 2*c2 + 3*c3 + 4*c4)
          if s2 ≤ 2 * (N : Int) then
            let s := Int.toNat (s2 / 2)
            let u := Int.toNat ((c1 + 4*c2 + 9*c3 + 16*c4) % 5)
            t := t.modify s (fun row => row.modify u (· + 1))
  return t

/-- Necklace excess `e_r`, `r = k mod 5 ≠ 0`, as a function of `v ∈ ℤ/5`. -/
def ex (r v : Nat) : Int :=
  if r = 1 then (if v = 0 then 1 else 0)
  else if r = 4 then (if v = 0 then -1 else 0)
  else if r = 2 then (if v = 0 ∨ v = 2 ∨ v = 3 then 1 else 0)
  else if r = 3 then (if v = 1 ∨ v = 4 then 1 else 0)
  else 0

def psi (j k : Nat) : G :=
  (List.range 5).foldl (fun acc (v : Nat) => gadd acc (gscale (ex (k % 5) v) (gbase ((j * v : Nat) : Int)))) gz

def Bser (j : Nat) : Array G := Array.ofFn (n := N + 1) fun t =>
  if t.val = 0 ∨ t.val % 5 = 0 then gz
  else (List.range (t.val + 1)).foldl
    (fun acc k => if k ≠ 0 ∧ t.val % k = 0 then gadd acc (psi j k) else acc) gz

def Aser (α : Nat) : Array G := cnt.map fun row =>
  (List.range 5).foldl (fun acc (u : Nat) => gadd acc (gscale ((row[u]! : Nat) : Int) (gbase ((α * u : Nat) : Int)))) gz

def a5 : Array Int := cnt.map fun row => ((row.foldl (· + ·) 0 : Nat) : Int)

def Mmax : Nat := 623

def Vser (α j : Nat) : Array G := Id.run do
  let A := Aser α
  let B := Bser j
  let mut out : Array G := #[]
  for M in [0:Mmax + 1] do
    let m := 5 * M + 4
    let mut acc := gz
    for a in [0:m + 1] do
      acc := gadd acc (gmul A[a]! B[m - a]!)
    out := out.push acc
  return out

def Wser (α j : Nat) : Array G := Id.run do
  let V := Vser α j
  let mut out : Array G := #[]
  for K in [0:Mmax + 1] do
    let mut acc := gz
    for M in [0:K + 1] do
      acc := gadd acc (gscale a5[K - M]! V[M]!)
    out := out.push acc
  return out

/-- For each of the 16 pairs: `W(K)` is constant (i.e. `0` in `ℚ(ζ₅)`) at every target `K ≤ 623`, and
(control, so that the identity is not vacuous) non-constant at some `K < 30` with `K ≡ 0, 1`. -/
def check : Bool :=
  (List.range 4).all fun a => (List.range 4).all fun b =>
    let W := Wser (a + 1) (b + 1)
    (List.range (Mmax + 1)).all (fun K => K % 5 < 2 || gconst W[K]!) &&
    (List.range 30).any (fun K => K % 5 < 2 && !gconst W[K]!)

/-- The cores of size `≤ N` found in the box: `a₅(L)` for `L ≤ 30`, against the known values
(`a₅(n) = ∑_{d ∣ n+1} (d/5) (n+1)/d`). -/
def a5known : List Int := [1,1,2,3,5,2,6,5,7,5,12,6,12,6,10,11,16,7,20,15,12,12,22,10,25,12,20,18,30,10,32]

def a5ok : Bool := (List.range 31).all fun L => a5[L]! == a5known[L]!

theorem a5_ok : a5ok = true := by native_decide
theorem s125_check : check = true := by native_decide

end Crank.K125.S125
