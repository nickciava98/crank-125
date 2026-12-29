import CrankFast.AutoK4
/-! # Normal forms for automata with `s + 1` states (core only, precompiled)

Transition tables `δ : Fin (s+1) → Fin 2 → Fin (s+1)`, slot `i = 2q + l` for the edge `(q, l)`.
* `normalG δ`: BFS normal form. For `k = kOf δ`: rows `< k` map into `< k`, rows `≥ k` are self-loops, every
  `1 ≤ p < k` is first entered (`fiN`) from a smaller state, and the first entering slots increase with `p`.
* `canonG δ c`: zero on tree edges and on rows `≥ k`, zero at the pivot (`pivotG`, the first free slot where the
  tree-normalised letter vector `vpr` is nonzero), first nonzero entry equal to 1.
* `canonListG δ`: all canonical weight tables. `Crank.K125.A6Norm` proves the reductions. -/
namespace CrankFast.A6Norm

variable {s : Nat}

/-- First `i ∈ [i0, i0 + fuel)` with `P i`, or `i0 + fuel`. -/
def findFrom (P : Nat → Bool) (i0 : Nat) : Nat → Nat
  | 0 => i0
  | fuel + 1 => if P i0 then i0 else findFrom P (i0 + 1) fuel

/-- State of slot `i`. -/
def slotQ (i : Nat) : Fin (s + 1) := ⟨i / 2 % (s + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Letter of slot `i`. -/
def slotL (i : Nat) : Fin 2 := ⟨i % 2, Nat.mod_lt _ (by decide)⟩

/-- Target of slot `i` (as a number; `s + 1` outside the table). -/
def tgt (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (i : Nat) : Nat :=
  if i < 2 * (s + 1) then (δ (slotQ i) (slotL i)).val else s + 1

/-- First slot entering `p`, or `2 (s + 1)`. -/
def fiN (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (p : Nat) : Nat :=
  findFrom (fun i => tgt δ i == p) 0 (2 * (s + 1))

/-- The normal-form conditions with `k` reachable states. -/
def condK (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (k : Nat) : Bool :=
  ((List.finRange (s + 1)).all fun q => (List.finRange 2).all fun l =>
    if q.val < k then decide ((δ q l).val < k) else decide (δ q l = q)) &&
  ((List.range (s + 1)).all fun p => !(decide (1 ≤ p) && decide (p < k)) ||
    (decide (fiN δ p < 2 * (s + 1)) && decide (fiN δ p / 2 < p) &&
      (p == 1 || decide (fiN δ (p - 1) < fiN δ p))))

/-- The number of reachable states (first `k ≥ 1` with `condK`). -/
def kOf (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) : Nat := findFrom (condK δ) 1 (s + 1)

/-- BFS normal form. -/
def normalG (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) : Bool := decide (kOf δ ≤ s + 1) && condK δ (kOf δ)

/-- Potential along the tree: `pot p = pot q + w q l` for the first edge `(q, l)` entering `p`. -/
def pot (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (w : Fin (s + 1) → Fin 2 → Fin 5) (p : Nat) : Fin 5 :=
  if h : 0 < p ∧ fiN δ p / 2 < p then pot δ w (fiN δ p / 2) + w (slotQ (fiN δ p)) (slotL (fiN δ p)) else 0
termination_by p
decreasing_by exact h.2

/-- Letter values `1, 2`. -/
def vv : Fin (s + 1) → Fin 2 → Fin 5 := fun _ l => if l.val = 0 then 1 else 2

/-- Tree edge: the first edge entering some `1 ≤ p < k`. -/
def isTree (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (q : Fin (s + 1)) (l : Fin 2) : Bool :=
  (List.range (s + 1)).any fun p => decide (1 ≤ p) && decide (p < kOf δ) && fiN δ p == 2 * q.val + l.val

/-- Slot forced to zero: tree edge or unreachable row. -/
def zeroSlot (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (i : Nat) : Bool :=
  !decide ((slotQ (s := s) i).val < kOf δ) || isTree δ (slotQ i) (slotL i)

/-- The letter vector made zero on the tree edges. -/
def vpr (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (q : Fin (s + 1)) (l : Fin 2) : Fin 5 :=
  vv q l - (pot δ vv (δ q l).val - pot δ vv q.val)

/-- The pivot: first free slot where `vpr ≠ 0` (or `2 (s + 1)`). -/
def pivotG (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) : Nat :=
  findFrom (fun i => !zeroSlot δ i && vpr δ (slotQ i) (slotL i) != 0) 0 (2 * (s + 1))

/-- The entries of a weight table in slot order. -/
def entries (c : Fin (s + 1) → Fin 2 → Fin 5) : List (Fin 5) :=
  (List.range (2 * (s + 1))).map fun i => c (slotQ i) (slotL i)

/-- Canonical weight table. -/
def canonG (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (c : Fin (s + 1) → Fin 2 → Fin 5) : Bool :=
  ((List.range (2 * (s + 1))).all fun i => !zeroSlot δ i || decide (c (slotQ i) (slotL i) = 0)) &&
  (!decide (pivotG δ < 2 * (s + 1)) || decide (c (slotQ (pivotG δ)) (slotL (pivotG δ)) = 0)) &&
  firstOne (entries c)

/-- Cartesian product of lists. -/
def prodL {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | L :: Ls => L.flatMap fun x => (prodL Ls).map (x :: ·)

/-- The digits allowed in slot `i`. -/
def allowed (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) (i : Nat) : List (Fin 5) :=
  if zeroSlot δ i || i == pivotG δ then [0] else F5

/-- A weight table from its entries in slot order. -/
def ofList (L : List (Fin 5)) : Fin (s + 1) → Fin 2 → Fin 5 := fun q l => L.getD (2 * q.val + l.val) 0

/-- All canonical weight tables of `δ`. -/
def canonListG (δ : Fin (s + 1) → Fin 2 → Fin (s + 1)) : List (Fin (s + 1) → Fin 2 → Fin 5) :=
  ((prodL ((List.range (2 * (s + 1))).map (allowed δ))).filter firstOne).map ofList

/-! ## Six states -/

abbrev normal6 (δ : Fin 6 → Fin 2 → Fin 6) : Bool := normalG δ
abbrev canon6 (δ : Fin 6 → Fin 2 → Fin 6) (c : Fin 6 → Fin 2 → Fin 5) : Bool := canonG δ c
abbrev canonList6 (δ : Fin 6 → Fin 2 → Fin 6) : List (Fin 6 → Fin 2 → Fin 5) := canonListG δ

/-- Transition table from its code `c < 6^12`. -/
def dOf6 (c : Nat) : Fin 6 → Fin 2 → Fin 6 := fun q l => ⟨(c / 6 ^ (2 * q.val + l.val)) % 6, Nat.mod_lt _ (by decide)⟩

end CrankFast.A6Norm
