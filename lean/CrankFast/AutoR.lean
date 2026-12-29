import CrankFast.AutoK
/-! # Additive automata read from the right: the transposed dynamic programme (core only, precompiled)

The statistic read from the right of `w` is the statistic of `w.reverse`. Over the ordered words the programme
keeps, instead of the sums for every start state, the coefficients `β_p` of the linear form `fv ↦ ∑_w wt_fv 0 (rev w)`
(`β_p` = the sum with final weights `e_p`); appending the block `1^m 2` acts on them by the transposed transition. -/
namespace CrankFast

section DPR
variable {R : Type} [Add R] [Mul R] [Sub R] [Zero R] [One R] {s : Nat}

/-- `(Gᵀ β)_p = ∑_{p' : run p' = p} c p' β_{p'}`, for the block with products `c` and end states `e`. -/
def scat (c : Vector R (s + 1)) (e : Vector (Fin (s + 1)) (s + 1)) (b : Vector R (s + 1)) : Vector R (s + 1) :=
  mkV fun p => (List.ofFn fun p' : Fin (s + 1) =>
    if e[(p' : Nat)]'p'.isLt = p then pick c p' * pick b p' else 0).sum

/-- Entry `n` of row `m` (reversed words) from row `m + 1` and the entries `< n` of row `m`. -/
def rowFR (m : Nat) (prev : Array (Vector R (s + 1))) (c : Vector R (s + 1)) (e : Vector (Fin (s + 1)) (s + 1))
    (A : Array (Vector R (s + 1))) : Vector R (s + 1) :=
  let n := A.size
  let b := prev.getD n zeroV
  if m + 2 ≤ n then
    let u := A.getD (n - (m + 2)) zeroV
    let g := scat c e u
    mkV fun p => pick b p + pick g p
  else b

/-- The reversed block `1^m 2`. -/
def rpre (m : Nat) : List Nat := List.replicate m 1 ++ [2]

def rowStepR (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (y : Fin (s + 1) → Fin 2 → R) (N m : Nat)
    (prev : Array (Vector R (s + 1))) : Array (Vector R (s + 1)) :=
  build (rowFR m prev (mkV fun q => prodW δ y q (rpre m)) (Vector.ofFn fun q => runW δ q (rpre m))) (N + 1)

/-- The row `m = N + 1`: only the empty word, whose form is `fv ↦ fv 0`. -/
def rowTopR (N : Nat) : Array (Vector R (s + 1)) :=
  build (fun A => if A.size = 0 then mkV (fun p => if p = 0 then 1 else 0) else zeroV) (N + 1)

def rowsR (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (y : Fin (s + 1) → Fin 2 → R) (N : Nat) :
    Nat → Array (Vector R (s + 1))
  | 0 => rowTopR N
  | k + 1 => rowStepR δ y N (N - k) (rowsR δ y N k)

/-- Ordered words reversed: `o_n = β(0, n) + (G₁)ᵀ o_{n-1}` (a letter 1 appended at the end). -/
def osIterR (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (y : Fin (s + 1) → Fin 2 → R)
    (B : Array (Vector R (s + 1))) : Nat → Vector R (s + 1)
  | 0 => B.getD 0 zeroV
  | n + 1 =>
    let o := osIterR δ y B n
    let b := B.getD (n + 1) zeroV
    let g := scat (mkV fun q => y q 0) (Vector.ofFn fun q => δ q 0) o
    mkV fun p => pick b p + pick g p

/-- `∑_{w ∈ E_N} wt 0 (rev w)`: all words minus the reversed ordered ones. -/
def totalR (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (y : Fin (s + 1) → Fin 2 → R) (fv : Fin (s + 1) → R)
    (N : Nat) : R :=
  pick (swIter δ y fv N).1 0 -
    (List.ofFn fun p => pick (osIterR δ y (rowsR δ y N (N + 1)) N) p * fv p).sum

end DPR

def totalRP (δ : Fin 3 → Fin 2 → Fin 3) (y : Fin 3 → Fin 2 → Fin P) (fv : Fin 3 → Fin P) (N : Nat) : Fin P :=
  totalR (s := 2) δ y fv N

/-- As `checkD3`, for the statistic read from the right. -/
def checkD3R (N : Nat) (d : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) : Bool :=
  let δ := mk3 d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2
  F5.all fun a00 => F5.all fun a01 => F5.all fun a10 => F5.all fun a11 => F5.all fun a20 => F5.all fun a21 =>
  let a := mk3 a00 a01 a10 a11 a20 a21
  !isRep δ a ||
  (let y : Fin 3 → Fin 2 → Fin P := fun q l => zt (a q l)
   let t0 := totalRP δ y (ev3 0) N
   let t1 := totalRP δ y (ev3 1) N
   let t2 := totalRP δ y (ev3 2) N
   F5.all fun f0 => F5.all fun f1 => F5.all fun f2 => zt f0 * t0 + zt f1 * t1 + zt f2 * t2 != 0)

def checkL3R (N : Nat) (l : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3)) : Bool := l.all (checkD3R N)

def zeros3R (N : Nat) (l : List (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3)) : Nat :=
  (l.filter fun d => !checkD3R N d).length

end CrankFast
