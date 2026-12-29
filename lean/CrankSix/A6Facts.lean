import CrankSix.A6Norm
/-! # Automata with 6 states: facts on every transition table (core only, precompiled)

For the code `c` of a table `δ`: the reachable set `reachG` is closed and contains 0; the BFS renaming `bfsP`
(inverse `bfsI`) brings the trimmed table to the normal form `normalG`; the rows of the unreached states come from
unreachable states. `facts` shares each computed piece (`normVec`, `ofVec`). `Crank.K125.A6Red` uses them. -/
namespace CrankFast.A6Norm

variable {s : Nat}

/-- One step of reachability. -/
def reachStep (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (R : Vector Bool (s + 1)) : Vector Bool (s + 1) :=
  Vector.ofFn fun p => R[p.1] || (List.finRange (s + 1)).any fun q => R[q.1] && (δ q 0 == p || δ q 1 == p)

/-- States reachable from 0 (`s + 1` steps). -/
def reachV (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) : Vector Bool (s + 1) :=
  (List.range (s + 1)).foldl (fun R _ => reachStep δ R) (Vector.ofFn fun p => p.1 == 0)

/-- A transition table stored as data (slot `2q + l`). -/
def toVec (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) : Vector (Fin (s + 1)) (2 * (s + 1)) :=
  Vector.ofFn fun i => δ (slotQ i.1) (slotL i.1)

/-- The table read back from its vector. -/
def ofVec (V : Vector (Fin (s + 1)) (2 * (s + 1))) (q : Fin (s + 1)) (l : Fin 2) : Fin (s + 1) :=
  V[2 * q.1 + l.1]'(by have := q.2; have := l.2; omega)

def reachG (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (q : Fin (s + 1)) : Bool := (reachV δ)[q.1]

/-- BFS order of the reachable states, then the others in increasing order. -/
def bfsOrd (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) : List (Fin (s + 1)) :=
  let go := fun (st : List (Fin (s + 1)) × Nat) (_ : Nat) =>
    let (ord, i) := st
    match ord[i]? with
    | none => (ord, i)
    | some q =>
      let t0 := δ q 0
      let ord := if ord.contains t0 then ord else ord ++ [t0]
      let t1 := δ q 1
      let ord := if ord.contains t1 then ord else ord ++ [t1]
      (ord, i + 1)
  let ord := ((List.range (s + 1)).foldl go ([0], 0)).1
  ord ++ (List.finRange (s + 1)).filter fun q => !ord.contains q

/-- Position of `q` in the list `o`. -/
def posIn (o : List (Fin (s + 1))) (q : Fin (s + 1)) : Fin (s + 1) :=
  let i := o.idxOf q
  if h : i < s + 1 then ⟨i, h⟩ else 0

/-- The renaming: `bfsP q` is the position of `q`. -/
def bfsP (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (q : Fin (s + 1)) : Fin (s + 1) := posIn (bfsOrd δ) q

/-- Its inverse: `bfsI p` is the state at position `p`. -/
def bfsI (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (p : Fin (s + 1)) : Fin (s + 1) := (bfsOrd δ).getD p.1 0

/-- Unreachable rows replaced by self-loops. -/
def trimG (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (q : Fin (s + 1)) (l : Fin 2) : Fin (s + 1) :=
  if reachG δ q then δ q l else q

/-- The normal table of `δ`. -/
def normT (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (p : Fin (s + 1)) (l : Fin 2) : Fin (s + 1) :=
  bfsP δ (trimG δ (bfsI δ p) l)

/-- The normal table, computed once (`R`, `o` shared). -/
def normVec (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) : Vector (Fin (s + 1)) (2 * (s + 1)) :=
  let R := reachV δ
  let o := bfsOrd δ
  Vector.ofFn fun i =>
    let q := o.getD (slotQ (s := s) i.1).1 0
    posIn o (if R[q.1] then δ q (slotL i.1) else q)

/-- All the facts for the table `δ` (each piece computed once). -/
def facts (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) : Bool :=
  let R := reachV δ
  let o := bfsOrd δ
  let V := normVec δ
  let δ2 := ofVec V
  let k := kOf δ2
  R[0] &&
  ((List.finRange (s + 1)).all fun q => (List.finRange 2).all fun l => !R[q.1] || R[(δ q l).1]) &&
  ((List.finRange (s + 1)).all fun q => o.getD (posIn o q).1 0 == q) && posIn o 0 == 0 &&
  (decide (k ≤ s + 1) && condK δ2 k) &&
  ((List.finRange (s + 1)).all fun q => decide (q.val < k) || !R[(o.getD q.1 0).1])

def facts6 (code : Nat) : Bool := facts (ofVec (toVec (dOf6 code)))

/-- `facts6` on the codes `lo, …, lo + len - 1`. -/
def factsRange6 (lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => facts6 lo && factsRange6 (lo + 1) len

end CrankFast.A6Norm
