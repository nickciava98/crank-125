import CrankFast.AutoK
/-! # Additive automata with `s + 1` states: prefilter on the counts of all words (precompiled)

For a transition table `δ` and transition weights `c` (in `Fin 5`), `counts N δ c` gives, for every final state `p`,
the numbers mod `2^64` of the words of weight `N` (start state 0) ending in `p`, by residue of the weight sum.
`prefOK N δ c` checks that for every final weight vector `f` with `f 0 = 0` some difference `x_f[j] - x_f[0]`,
`x_f[j] = ∑_p counts[p][j - f p]`, is not within `Bnd` of `0` mod `2^64`. Correctness: `Crank.K125.A6Count`. -/
namespace CrankFast

/-- Five counts mod `2^64`, one per residue mod 5. -/
structure V5 where
  x0 : UInt64
  x1 : UInt64
  x2 : UInt64
  x3 : UInt64
  x4 : UInt64
  deriving Inhabited

namespace V5

def z : V5 := ⟨0, 0, 0, 0, 0⟩

@[inline] def add (u v : V5) : V5 := ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3, u.x4 + v.x4⟩

/-- Component `j`. -/
def get (u : V5) : Fin 5 → UInt64
  | ⟨0, _⟩ => u.x0
  | ⟨1, _⟩ => u.x1
  | ⟨2, _⟩ => u.x2
  | ⟨3, _⟩ => u.x3
  | _ => u.x4

/-- Multiplication by `ζ^r`: component `j` moves to `j + r`. -/
@[inline] def rot (u : V5) : Fin 5 → V5
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => ⟨u.x4, u.x0, u.x1, u.x2, u.x3⟩
  | ⟨2, _⟩ => ⟨u.x3, u.x4, u.x0, u.x1, u.x2⟩
  | ⟨3, _⟩ => ⟨u.x2, u.x3, u.x4, u.x0, u.x1⟩
  | _ => ⟨u.x1, u.x2, u.x3, u.x4, u.x0⟩

/-- Componentwise negation. -/
def neg (u : V5) : V5 := ⟨0 - u.x0, 0 - u.x1, 0 - u.x2, 0 - u.x3, 0 - u.x4⟩

/-- Differences `v[j] - v[0]` of `v = rot u r`. -/
@[inline] def dif (u : V5) (r : Fin 5) : V5 :=
  let v := u.rot r
  ⟨0, v.x1 - v.x0, v.x2 - v.x0, v.x3 - v.x0, v.x4 - v.x0⟩

end V5

section
variable {s : Nat}

/-- Adds `rot (src[q]) (cl[q])` to `acc[dl[q]]` for every `q < k` (tail recursive, `q = k - 1` first). -/
def pushA (dl : Vector (Fin (s + 1)) (s + 1)) (cl : Vector (Fin 5) (s + 1)) (src : Vector V5 (s + 1)) :
    Nat → Vector V5 (s + 1) → Vector V5 (s + 1)
  | 0, acc => acc
  | k + 1, acc =>
    if h : k < s + 1 then
      let p := dl[k]
      pushA dl cl src k (acc.set p.1 ((acc[p.1]'p.2).add ((src[k]).rot cl[k])) p.2)
    else pushA dl cl src k acc

def zeroA : Vector V5 (s + 1) := Vector.replicate (s + 1) V5.z

/-- Only the empty word, in state 0. -/
def startA : Vector V5 (s + 1) := (zeroA (s := s)).set 0 ⟨1, 0, 0, 0, 0⟩ (Nat.succ_pos s)

/-- `fwd n = (u_n, u_{n+1})`; the letter `1` is read with `(d0, c0)`, the letter `2` with `(d1, c1)`. -/
def fwd (d0 d1 : Vector (Fin (s + 1)) (s + 1)) (c0 c1 : Vector (Fin 5) (s + 1)) :
    Nat → Vector V5 (s + 1) × Vector V5 (s + 1)
  | 0 => (startA, pushA d0 c0 startA (s + 1) zeroA)
  | n + 1 =>
    let p := fwd d0 d1 c0 c1 n
    (p.2, pushA d1 c1 p.1 (s + 1) (pushA d0 c0 p.2 (s + 1) zeroA))

/-- The counts `u_N`: entry `p`, component `j` = number mod `2^64` of words of weight `N` ending in `p` with weight
sum `≡ j`. -/
def counts (N : Nat) (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) :
    Vector V5 (s + 1) :=
  (fwd (Vector.ofFn fun q => δ q 0) (Vector.ofFn fun q => δ q 1) (Vector.ofFn fun q => c q 0)
    (Vector.ofFn fun q => c q 1) N).1

/-- `|O_124| = p(124)`. -/
def Bnd : UInt64 := 2841940500

/-- `x` is within `Bnd` of `0` mod `2^64`. -/
@[inline] def small (x : UInt64) : Bool := x ≤ Bnd || 0 - Bnd ≤ x

/-- Entry `5 q + r` is `dif U[q] r`. -/
def gtab (U : Vector V5 (s + 1)) : Array V5 :=
  Array.ofFn (n := (s + 1) * 5) fun i =>
    V5.dif (U[i.1 / 5]'(by omega)) ⟨i.1 % 5, Nat.mod_lt _ (by decide)⟩

/-- Loop over the final weights of the states `k, …, k + m - 1`, carrying the differences `d1..d4`: `true` iff
every choice leaves some difference failing `ok`. -/
@[specialize ok]
def fl (ok : UInt64 → Bool) (G : Array V5) : Nat → Nat → UInt64 → UInt64 → UInt64 → UInt64 → Bool
  | 0, _, d1, d2, d3, d4 => !(ok d1 && ok d2 && ok d3 && ok d4)
  | m + 1, k, d1, d2, d3, d4 =>
    let g0 := G.getD (5 * k) V5.z
    let g1 := G.getD (5 * k + 1) V5.z
    let g2 := G.getD (5 * k + 2) V5.z
    let g3 := G.getD (5 * k + 3) V5.z
    let g4 := G.getD (5 * k + 4) V5.z
    fl ok G m (k + 1) (d1 + g0.x1) (d2 + g0.x2) (d3 + g0.x3) (d4 + g0.x4) &&
    fl ok G m (k + 1) (d1 + g1.x1) (d2 + g1.x2) (d3 + g1.x3) (d4 + g1.x4) &&
    fl ok G m (k + 1) (d1 + g2.x1) (d2 + g2.x2) (d3 + g2.x3) (d4 + g2.x4) &&
    fl ok G m (k + 1) (d1 + g3.x1) (d2 + g3.x2) (d3 + g3.x3) (d4 + g3.x4) &&
    fl ok G m (k + 1) (d1 + g4.x1) (d2 + g4.x2) (d3 + g4.x3) (d4 + g4.x4)

/-- **The prefilter**: for every `f` with `f 0 = 0`, some `x_f[j] - x_f[0]` (`j = 1..4`) is not small. -/
def prefOK (N : Nat) (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) : Bool :=
  let G := gtab (counts N δ c)
  let g := G.getD 0 V5.z
  fl small G s 1 g.x1 g.x2 g.x3 g.x4

end

/-! ## The exact check: ordered words, forward -/

section Ordered
variable {s : Nat}

/-- Weight sum of the run of a word read from `q`. -/
def csum (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) : Fin (s + 1) → List Nat → Fin 5
  | _, [] => 0
  | q, x :: w => c q (li x) + csum δ c (δ q (li x)) w

/-- Only the word `1^n`, from state 0. -/
def onesV (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) (n : Nat) : Vector V5 (s + 1) :=
  let w := List.replicate n 1
  (zeroA (s := s)).set (runW δ 0 w).1 ((V5.rot ⟨1, 0, 0, 0, 0⟩) (csum δ c 0 w)) (runW δ 0 w).2

/-- Row `k + 1` (words with all tails `≤ k`) from row `k` (`prev`): entry `n` adds the words ending in `2 1^k`. -/
def rowO (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) (N k : Nat)
    (prev : Array (Vector V5 (s + 1))) : Array (Vector V5 (s + 1)) :=
  let dl : Vector (Fin (s + 1)) (s + 1) := Vector.ofFn fun q => runW δ q (pre k)
  let cl : Vector (Fin 5) (s + 1) := Vector.ofFn fun q => csum δ c q (pre k)
  build (fun A =>
    let n := A.size
    let b := prev.getD n zeroA
    if k + 2 ≤ n then pushA dl cl (A.getD (n - (k + 2)) zeroA) (s + 1) b else b) (N + 1)

/-- `rowsO k`: the counts of the ordered words with all tails `< k`, entries `n = 0..N`. -/
def rowsO (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) (N : Nat) :
    Nat → Array (Vector V5 (s + 1))
  | 0 => Array.ofFn (n := N + 1) fun n => onesV δ c n.1
  | k + 1 => rowO δ c N k (rowsO δ c N k)

/-- Counts mod `2^64` of the ordered words of weight `N` by final state and residue. -/
def ordCounts (N : Nat) (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) :
    Vector V5 (s + 1) :=
  (rowsO δ c N N).getD N zeroA

/-- Counts on `E_N = W_N \ O_N`. -/
def eCounts (N : Nat) (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) :
    Vector V5 (s + 1) :=
  let U := counts N δ c
  let O := ordCounts N δ c
  Vector.ofFn fun q => U[q.1].add (O[q.1].neg)

/-- **The exact check**: for every `f` with `f 0 = 0`, the counts on `E_N` are not all equal mod `2^64`. -/
def exactOK (N : Nat) (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) : Bool :=
  let G := gtab (eCounts N δ c)
  let g := G.getD 0 V5.z
  fl (fun x => x == 0) G s 1 g.x1 g.x2 g.x3 g.x4

/-- The check of a pair `(δ, c)`: the prefilter, and the exact check only if it fails. -/
def checkPair (N : Nat) (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) : Bool :=
  prefOK N δ c || exactOK N δ c

end Ordered

/-! ## The exact check read from the right: reversed ordered words, forward -/

section OrderedR
variable {s : Nat}

/-- Row `k` of the reversed blocks (`k = N + 1 - m`): entry `n` counts the reversals of the words of `Bset k n`. -/
def rowRO (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) (N k : Nat)
    (prev : Array (Vector V5 (s + 1))) : Array (Vector V5 (s + 1)) :=
  let blk := List.replicate k 1 ++ [2]
  let dl : Vector (Fin (s + 1)) (s + 1) := Vector.ofFn fun q => runW δ q blk
  let cl : Vector (Fin 5) (s + 1) := Vector.ofFn fun q => csum δ c q blk
  build (fun A =>
    let n := A.size
    let b := prev.getD n zeroA
    if k + 2 ≤ n then pushA dl cl (A.getD (n - (k + 2)) zeroA) (s + 1) b else b) (N + 1)

/-- `rowsRO m` is the row `k = N + 1 - m`. -/
def rowsRO (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) (N : Nat) :
    Nat → Array (Vector V5 (s + 1))
  | 0 => Array.ofFn (n := N + 1) fun n => if n.1 = 0 then startA else zeroA
  | m + 1 => rowRO δ c N (N - m) (rowsRO δ c N m)

/-- Reversed ordered words: `osRO n` from the row `k = 0`, appending the letter `1`. -/
def osRO (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) (B : Array (Vector V5 (s + 1))) :
    Nat → Vector V5 (s + 1)
  | 0 => B.getD 0 zeroA
  | n + 1 =>
    pushA (Vector.ofFn fun q => δ q 0) (Vector.ofFn fun q => c q 0) (osRO δ c B n) (s + 1) (B.getD (n + 1) zeroA)

/-- Counts mod `2^64` of the reversed ordered words of weight `N` by final state and residue. -/
def ordCountsR (N : Nat) (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) :
    Vector V5 (s + 1) :=
  osRO δ c (rowsRO δ c N (N + 1)) N

def eCountsR (N : Nat) (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) :
    Vector V5 (s + 1) :=
  let U := counts N δ c
  let O := ordCountsR N δ c
  Vector.ofFn fun q => U[q.1].add (O[q.1].neg)

/-- The exact check for the statistic read from the right. -/
def exactOKR (N : Nat) (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) : Bool :=
  let G := gtab (eCountsR N δ c)
  let g := G.getD 0 V5.z
  fl (fun x => x == 0) G s 1 g.x1 g.x2 g.x3 g.x4

/-- Both reading directions: the prefilter is common (all words are closed under reversal). -/
def checkBoth (N : Nat) (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) : Bool :=
  prefOK N δ c || (exactOK N δ c && exactOKR N δ c)

end OrderedR

end CrankFast
