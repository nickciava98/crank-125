/-! # Additive automata with `s + 1` states: the dynamic programme (core only, precompiled)

Generic in the coefficient type `R`; `Crank.K125.AutoK` proves it correct over any commutative ring and runs the
checker below, instantiated with `Fin P`, through `native_decide`. This module imports nothing from Mathlib, so
that `precompileModules` turns it into native code. -/
namespace CrankFast

/-- Letter index: `2 ↦ 1`, every other letter `↦ 0`. -/
def li (x : Nat) : Fin 2 := if x = 2 then 1 else 0

/-- The prefix `2 1^m`. -/
def pre (m : Nat) : List Nat := 2 :: List.replicate m 1

/-- Array built by pushing `F A` onto `A`, `k` times. -/
def build {α : Type} (F : Array α → α) : Nat → Array α
  | 0 => #[]
  | k + 1 => let A := build F k; A.push (F A)

section DP
variable {R : Type} [Add R] [Mul R] [Sub R] [Zero R] [One R] {s : Nat}

/-- Component `q` of a vector. -/
def pick (u : Vector R (s + 1)) (q : Fin (s + 1)) : R := u[(q : Nat)]'q.isLt

/-- The vector `(g 0, …, g s)`. -/
def mkV (g : Fin (s + 1) → R) : Vector R (s + 1) := Vector.ofFn g

/-- Product of `y` along the run of a word. -/
def prodW (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (y : Fin (s + 1) → Fin 2 → R) :
    Fin (s + 1) → List Nat → R
  | _, [] => 1
  | q, x :: w => y q (li x) * prodW δ y (δ q (li x)) w

/-- The state reached after a word. -/
def runW (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) : Fin (s + 1) → List Nat → Fin (s + 1)
  | q, [] => q
  | q, x :: w => runW δ (δ q (li x)) w

/-- All words: `swIter n = (S_n, S_{n+1})`. -/
def swIter (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (y : Fin (s + 1) → Fin 2 → R)
    (fv : Fin (s + 1) → R) : Nat → Vector R (s + 1) × Vector R (s + 1)
  | 0 => (mkV fv, mkV fun q => y q 0 * fv (δ q 0))
  | n + 1 =>
    let p := swIter δ y fv n
    (p.2, mkV fun q => y q 0 * pick p.2 (δ q 0) + y q 1 * pick p.1 (δ q 1))

/-- The zero vector. -/
def zeroV : Vector R (s + 1) := mkV fun _ => 0

/-- Entry `n` of row `m` from row `m + 1` (`prev`) and the entries `< n` of row `m` (`A`). -/
def rowF (m : Nat) (prev : Array (Vector R (s + 1))) (p : Vector R (s + 1)) (e : Vector (Fin (s + 1)) (s + 1))
    (A : Array (Vector R (s + 1))) : Vector R (s + 1) :=
  let n := A.size
  let b := prev.getD n zeroV
  if m + 2 ≤ n then
    let u := A.getD (n - (m + 2)) zeroV
    mkV fun q => pick b q + pick p q * pick u (e[(q : Nat)]'q.isLt)
  else b

/-- Row `m` (indices `0..N`) from row `m + 1`. -/
def rowStep (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (y : Fin (s + 1) → Fin 2 → R) (N m : Nat)
    (prev : Array (Vector R (s + 1))) : Array (Vector R (s + 1)) :=
  build (rowF m prev (mkV fun q => prodW δ y q (pre m)) (Vector.ofFn fun q => runW δ q (pre m))) (N + 1)

/-- The row `m = N + 1`: only the empty word. -/
def rowTop (fv : Fin (s + 1) → R) (N : Nat) : Array (Vector R (s + 1)) :=
  build (fun A => if A.size = 0 then mkV fv else zeroV) (N + 1)

/-- `rows k` is the row `m = N + 1 - k`. -/
def rows (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (y : Fin (s + 1) → Fin 2 → R) (fv : Fin (s + 1) → R)
    (N : Nat) : Nat → Array (Vector R (s + 1))
  | 0 => rowTop fv N
  | k + 1 => rowStep δ y N (N - k) (rows δ y fv N k)

/-- Ordered words: `osIter B n = O_n`, from the row `B` of `m = 0`. -/
def osIter (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (y : Fin (s + 1) → Fin 2 → R)
    (B : Array (Vector R (s + 1))) : Nat → Vector R (s + 1)
  | 0 => B.getD 0 zeroV
  | n + 1 =>
    let o := osIter δ y B n
    let b := B.getD (n + 1) zeroV
    mkV fun q => pick b q + y q 0 * pick o (δ q 0)

/-- `∑_{w ∈ E_N} wt 0 w`: all words minus the ordered ones. -/
def total (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (y : Fin (s + 1) → Fin 2 → R) (fv : Fin (s + 1) → R)
    (N : Nat) : R :=
  pick (swIter δ y fv N).1 0 - pick (osIter δ y (rows δ y fv N (N + 1)) N) 0

end DP

/-! ## The checker for three states, in `Fin P` -/

/-- A prime `≡ 1 (mod 5)` (as in `Crank.K125.Auto`). -/
abbrev P : Nat := 2147482501

/-- `ζ^i`, `ζ = 2^((P-1)/5)` of order 5. -/
def zt : Fin 5 → Fin P := fun i => #[1, 2600993, 594707899, 1584355908, 2113300201][(i : Nat)]!

/-- A table `Fin 3 → Fin 2 → α` from its six entries. -/
def mk3 {α : Type} (x00 x01 x10 x11 x20 x21 : α) : Fin 3 → Fin 2 → α :=
  fun q l => if q = 0 then (if l = 0 then x00 else x01) else if q = 1 then (if l = 0 then x10 else x11)
    else (if l = 0 then x20 else x21)

/-- The basis vector `e_j`. -/
def ev3 (j : Fin 3) : Fin 3 → Fin P := fun q => if q = j then 1 else 0

def F5 : List (Fin 5) := List.finRange 5
def F3 : List (Fin 3) := List.finRange 3

/-- Code of a weight table, for the lexicographic order. -/
def enc (a : Fin 3 → Fin 2 → Fin 5) : Nat :=
  (a 0 0).val + 5 * (a 0 1).val + 25 * (a 1 0).val + 125 * (a 1 1).val + 625 * (a 2 0).val
    + 3125 * (a 2 1).val

/-- The coboundary shift `a - dh`, `(dh)(q, l) = h(δ q l) - h q`. -/
def cob (δ : Fin 3 → Fin 2 → Fin 3) (a : Fin 3 → Fin 2 → Fin 5) (h : Fin 3 → Fin 5) : Fin 3 → Fin 2 → Fin 5 :=
  fun q l => a q l - (h (δ q l) - h q)

/-- `a` has the least code in its coboundary class. -/
def isRep (δ : Fin 3 → Fin 2 → Fin 3) (a : Fin 3 → Fin 2 → Fin 5) : Bool :=
  F5.all fun h1 => F5.all fun h2 => decide (enc a ≤ enc (cob δ a (fun q => if q = 0 then 0 else if q = 1 then h1 else h2)))

/-- The programme in `Fin P`, with the core instances. -/
def totalP (δ : Fin 3 → Fin 2 → Fin 3) (y : Fin 3 → Fin 2 → Fin P) (fv : Fin 3 → Fin P) (N : Nat) : Fin P :=
  total (s := 2) δ y fv N

/-- For one `δ`: for every class representative `a` and every `f`, the character sum on `E_N` is nonzero. -/
def checkD3 (N : Nat) (d : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) : Bool :=
  let δ := mk3 d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2
  F5.all fun a00 => F5.all fun a01 => F5.all fun a10 => F5.all fun a11 => F5.all fun a20 => F5.all fun a21 =>
  let a := mk3 a00 a01 a10 a11 a20 a21
  !isRep δ a ||
  (let y : Fin 3 → Fin 2 → Fin P := fun q l => zt (a q l)
   let t0 := totalP δ y (ev3 0) N
   let t1 := totalP δ y (ev3 1) N
   let t2 := totalP δ y (ev3 2) N
   F5.all fun f0 => F5.all fun f1 => F5.all fun f2 => zt f0 * t0 + zt f1 * t1 + zt f2 * t2 != 0)

/-- The 729 transition tables. -/
def deltas3 : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  F3.flatMap fun d0 => F3.flatMap fun d1 => F3.flatMap fun d2 => F3.flatMap fun d3 => F3.flatMap fun d4 =>
    F3.map fun d5 => (d0, d1, d2, d3, d4, d5)

def checkL3 (N : Nat) (l : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3)) : Bool := l.all (checkD3 N)

/-- Number of class representatives with a zero character sum for some `f` (sanity checks at small `N`). -/
def zeros3 (N : Nat) (l : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3)) : Nat :=
  (l.filter fun d => !checkD3 N d).length

end CrankFast
