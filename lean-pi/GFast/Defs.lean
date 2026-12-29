/-! # Theorem G: the fast checker (precompiled, core Lean only)

Statistic `s = a·c + b·m` modulo 125 on the partitions of `n`, `v = (a₁..a₄, b₀..b₄)`. By the law of `Pi/GLaw.lean`,
`T(v) = Σ_λ g^{s(λ)} = Σ_{w ≤ n/5} A_w(v) B_w(v)` in `F_P`, with `A_w = Σ_{size2 c = 2(n−5w)} g^{a·c}` and `B_w` the
coefficient of `q^w` in `Π_r Σ_k p(k) g^{b_r k} qᵏ`. A table for a base vector `u` has the entries
`T(u + 25 t)`, `t = (digits of ta, digits of tb)`, `ta < 5⁴`, `tb < 5⁵`.

Levels: 1 (`T(25x)` for the canonical digit vectors `x`), 2 (`T(5x + 25y)`), 3 (`T(z + 25t)`, `z = x + 5y`):
a vector is canonical at level `L` when its `b`-part is sorted by the key of its first `L` base-5 digits (low digit
first) and its first coordinate `≢ 0 (mod 5)` is `≡ 1 (mod 5^L)`. Soundness: `Pi/GCert.lean`. -/
namespace GF

/-- Digit `j` of `t` in base 5. -/
@[inline] def dig (t j : Nat) : Nat := t / 5 ^ j % 5

/-- An array of size `n` with entries `f 0, …, f (n − 1)`. -/
def tab (n : Nat) (f : Nat → Nat) : Array Nat := Array.ofFn (n := n) (fun i => f i.val)

/-- `acc + Σ_{i < k} f i`, as a loop. -/
def sumTo (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => sumTo f k (acc + f k)

/-- `g^e mod P`, `e < 125`. -/
def gpow (P g : Nat) : Array Nat := tab 125 (fun e => g ^ e % P)

/-- `p(0), …, p(24)`. -/
def pvalF : List Nat :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575]

abbrev C := Int × Int × Int × Int

def bx : List Int := (List.range 19).map (fun i : Nat => (i : Int) - 9)

def s2 (c : C) : Int :=
  5 * ((c.1 + c.2.1 + c.2.2.1 + c.2.2.2) ^ 2 + c.1 ^ 2 + c.2.1 ^ 2 + c.2.2.1 ^ 2 + c.2.2.2 ^ 2) +
    2 * (c.1 + 2 * c.2.1 + 3 * c.2.2.1 + 4 * c.2.2.2)

/-- The product of two lists (the same definition as Mathlib's `List.product`). -/
def lprod {α β : Type} (l₁ : List α) (l₂ : List β) : List (α × β) := l₁.flatMap fun a => l₂.map (Prod.mk a)

def allBox : List C := lprod bx (lprod bx (lprod bx bx))

/-- The charge vectors with `size2 = 2N` in the box `[-9, 9]⁴` (all of them for `N ≤ 124`). -/
def coresL (N : Nat) : List C := allBox.filter (fun c => s2 c == 2 * (N : Int))

/-- `(x · c) mod 125`. -/
@[inline] def ea (x0 x1 x2 x3 : Nat) (c : C) : Nat :=
  (((x0 : Int) * c.1 + (x1 : Int) * c.2.1 + (x2 : Int) * c.2.2.1 + (x3 : Int) * c.2.2.2) % 125).toNat

/-- The context of a run: `P`, `W = n/5`, powers of `g`, `p(k) mod P`, the cores by `w`. -/
structure Ctx where
  P : Nat
  W : Nat
  gp : Array Nat
  pk : Array Nat
  cl : Array (List C)

def mkCtx (n P g : Nat) : Ctx :=
  { P := P, W := n / 5, gp := gpow P g, pk := tab 25 (fun k => pvalF.getD k 0 % P),
    cl := Array.ofFn (n := n / 5 + 1) (fun w => coresL (n - 5 * w.val)) }

/-- `A_w` for the `a`-part `x`. -/
def aval (K : Ctx) (L : List C) (x0 x1 x2 x3 : Nat) : Nat :=
  (L.foldl (fun acc c => acc + K.gp.getD (ea x0 x1 x2 x3 c) 0) 0) % K.P

def arow (K : Ctx) (x0 x1 x2 x3 : Nat) : Array Nat :=
  tab (K.W + 1) (fun w => aval K (K.cl.getD w []) x0 x1 x2 x3)

/-- `Σ_k p(k) g^{yk} qᵏ`. -/
def poly (K : Ctx) (y : Nat) : Array Nat :=
  tab (K.W + 1) (fun k => K.pk.getD k 0 * K.gp.getD (y * k % 125) 0 % K.P)

def conv (K : Ctx) (A B : Array Nat) : Array Nat :=
  tab (K.W + 1) (fun j => sumTo (fun i => A.getD i 0 * B.getD (j - i) 0) (j + 1) 0 % K.P)

def delta (K : Ctx) : Array Nat := tab (K.W + 1) (fun j => if j = 0 then 1 else 0)

def chain (K : Ctx) : List (Array Nat) → Array Nat
  | [] => delta K
  | A :: L => conv K A (chain K L)

/-- `B_w` for the `b`-part `y`. -/
def bcol (K : Ctx) (y0 y1 y2 y3 y4 : Nat) : Array Nat :=
  chain K [poly K y0, poly K y1, poly K y2, poly K y3, poly K y4]

def dotW (K : Ctx) (A B : Array Nat) : Nat := sumTo (fun w => A.getD w 0 * B.getD w 0) (K.W + 1) 0 % K.P

/-- The `a`-part of `u + 25 t` and the `b`-part. -/
def arowAt (K : Ctx) (u : Array Nat) (ta : Nat) : Array Nat :=
  arow K (u.getD 0 0 + 25 * dig ta 0) (u.getD 1 0 + 25 * dig ta 1) (u.getD 2 0 + 25 * dig ta 2) (u.getD 3 0 + 25 * dig ta 3)

def bcolAt (K : Ctx) (u : Array Nat) (tb : Nat) : Array Nat :=
  bcol K (u.getD 4 0 + 25 * dig tb 0) (u.getD 5 0 + 25 * dig tb 1) (u.getD 6 0 + 25 * dig tb 2)
    (u.getD 7 0 + 25 * dig tb 3) (u.getD 8 0 + 25 * dig tb 4)

/-- `T(v)` at one vector. -/
def single (K : Ctx) (v : Array Nat) : Nat := dotW K (arowAt K v 0) (bcolAt K v 0)

/-! ## Canonical vectors -/

/-- The key of the first `L` digits, low digit first. -/
def keyL : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, x => keyL L x * 5 + dig x L

def sortedB (L : Nat) (b : Nat → Nat) : Bool :=
  keyL L (b 0) ≤ keyL L (b 1) && keyL L (b 1) ≤ keyL L (b 2) && keyL L (b 2) ≤ keyL L (b 3) &&
    keyL L (b 3) ≤ keyL L (b 4)

/-- The first coordinate `≢ 0 (mod 5)`, or 9. -/
def firstNZ (u : Array Nat) : Nat := ((List.range 9).find? (fun j => u.getD j 0 % 5 != 0)).getD 9

def canonL (L : Nat) (u : Array Nat) : Bool :=
  sortedB L (fun r => u.getD (4 + r) 0) && (firstNZ u < 9 && u.getD (firstNZ u) 0 % 5 ^ L == 1)

/-- The digit vector of `(ta, tb)`. -/
def dv (ta tb : Nat) : Array Nat := tab 9 (fun j => if j < 4 then dig ta j else dig tb (j - 4))

/-- `u + m · dv ta tb`. -/
def addv (u : Array Nat) (m ta tb : Nat) : Array Nat := tab 9 (fun j => u.getD j 0 + m * (dv ta tb).getD j 0)

/-- Lifts of `z` (level `L − 1`) that can be canonical at level `L`. -/
def liftsA (z : Array Nat) : List Nat :=
  (List.range 625).filter (fun ta => !(firstNZ z < 4) || dig ta (firstNZ z) == 0)

def liftsB (L : Nat) (z : Array Nat) : List Nat :=
  (List.range 3125).filter (fun tb => (!(4 ≤ firstNZ z) || dig tb (firstNZ z - 4) == 0) &&
    sortedB L (fun r => z.getD (4 + r) 0 + 5 ^ (L - 1) * dig tb r))

/-- The zeros of the table of `u` on `LA × LB` that pass `keep`. -/
def zerosOf (K : Ctx) (u : Array Nat) (LA LB : List Nat) (keep : Nat → Nat → Bool) : List (Nat × Nat) :=
  let cols := LB.map (fun tb => (tb, bcolAt K u tb))
  LA.flatMap (fun ta =>
    let ar := arowAt K u ta
    (cols.filter (fun p => dotW K ar p.2 == 0 && keep ta p.1)).map (fun p => (ta, p.1)))

/-- Level 1: the canonical `x` with `T(25x) = 0`. -/
def zeros1 (K : Ctx) : List (Array Nat) :=
  (zerosOf K (tab 9 (fun _ => 0)) (List.range 625) (List.range 3125) (fun ta tb => canonL 1 (dv ta tb))).map
    (fun p => dv p.1 p.2)

/-- Level 2: the canonical `z = x + 5y` with `T(5z) = 0`. -/
def zeros2 (K : Ctx) (x : Array Nat) : List (Array Nat) :=
  (zerosOf K (tab 9 (fun j => 5 * x.getD j 0)) (liftsA x) (liftsB 2 x)
    (fun ta tb => canonL 2 (addv x 5 ta tb))).map (fun p => addv x 5 p.1 p.2)

/-- Level 3: every canonical lift `v = z + 25t` has `T(v) ≠ 0` in `F_{P₁}` or in `F_{P₂}`. -/
def check3 (K K2 : Ctx) (z : Array Nat) : Bool :=
  let cols := (liftsB 3 z).map (fun tb => (tb, bcolAt K z tb))
  (liftsA z).all (fun ta =>
    let ar := arowAt K z ta
    cols.all (fun p => dotW K ar p.2 != 0 || single K2 (addv z 25 ta p.1) != 0))

/-- Part `k` (size `S`) of the level-1 zeros. -/
def part (n P1 g1 P2 g2 S k : Nat) : Bool :=
  let K := mkCtx n P1 g1
  let K2 := mkCtx n P2 g2
  (((zeros1 K).drop (k * S)).take S).all (fun x => (zeros2 K x).all (fun z => check3 K K2 z))

/-- The number of level-1 zeros and `T(0) ≠ 0`. -/
def head (n P1 g1 : Nat) : Nat × Bool :=
  let K := mkCtx n P1 g1
  ((zeros1 K).length, single K (tab 9 (fun _ => 0)) != 0)

end GF
