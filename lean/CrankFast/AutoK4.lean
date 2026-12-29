import CrankFast.AutoK
/-! # The checker for four states (core only, precompiled)

Transition tables `δ : Fin 4 → Fin 2 → Fin 4` and weight tables `a : Fin 4 → Fin 2 → Fin 5` are coded by natural
numbers (base 4 and base 5, entry `(q, l)` at position `2q + l`). The checker runs only on the tables in BFS normal
form (`normal`) and on the weight tables in canonical form (`canon`): zero on the tree edges and on the unreachable
rows, first nonzero entry equal to 1. `Crank.K125.AutoK4` proves that these reductions lose nothing. -/
namespace CrankFast

/-- Transition table from its code `c < 4^8`. -/
def dOf (c : Nat) : Fin 4 → Fin 2 → Fin 4 := fun q l => ⟨(c / 4 ^ (2 * q.val + l.val)) % 4, Nat.mod_lt _ (by decide)⟩

/-- Weight table from its code `c < 5^8`. -/
def aOf (c : Nat) : Fin 4 → Fin 2 → Fin 5 := fun q l => ⟨(c / 5 ^ (2 * q.val + l.val)) % 5, Nat.mod_lt _ (by decide)⟩

/-- Final weights from their code `c < 5^4`. -/
def fOf (c : Nat) : Fin 4 → Fin 5 := fun q => ⟨(c / 5 ^ q.val) % 5, Nat.mod_lt _ (by decide)⟩

def F4 : List (Fin 4) := List.finRange 4
def F2 : List (Fin 2) := List.finRange 2

/-- One step of reachability: `R` plus the targets of the states of `R`. -/
def reachStep (δ : Fin 4 → Fin 2 → Fin 4) (R : Fin 4 → Bool) : Fin 4 → Bool :=
  fun p => R p || F4.any fun q => R q && F2.any fun l => decide (δ q l = p)

/-- The states reachable from `0` (three steps suffice for four states). -/
def reach (δ : Fin 4 → Fin 2 → Fin 4) : Fin 4 → Bool :=
  reachStep δ (reachStep δ (reachStep δ (fun p => decide (p = 0))))

/-- Number of reachable states. -/
def nreach (δ : Fin 4 → Fin 2 → Fin 4) : Nat := (F4.filter fun q => reach δ q).length

/-- The first edge `(q, l)` (in the order `2q + l`) that enters `p`, as the code `2q + l`, or `8`. -/
def firstIn (δ : Fin 4 → Fin 2 → Fin 4) (p : Fin 4) : Nat :=
  ((List.range 8).find? fun i => decide ((δ ⟨i / 2 % 4, Nat.mod_lt _ (by decide)⟩ ⟨i % 2, Nat.mod_lt _ (by decide)⟩) = p)).getD 8

/-- BFS normal form: the reachable states are `0, …, k-1`, each `p ≥ 1` among them is entered first from a smaller
state, in increasing order of first entering edge, and the unreachable states are self-loops. -/
def normal (δ : Fin 4 → Fin 2 → Fin 4) : Bool :=
  let k := nreach δ
  F4.all fun p =>
    (decide (p.val < k) == reach δ p) &&
    (if p.val < k then (p.val == 0 || (decide (firstIn δ p / 2 < p.val) &&
        (p.val == 1 || decide (firstIn δ ⟨p.val - 1, by omega⟩ < firstIn δ p))))
     else F2.all fun l => decide (δ p l = p))

/-- Is `(q, l)` a tree edge (the first edge entering a reachable state `≠ 0`)? -/
def isTree (δ : Fin 4 → Fin 2 → Fin 4) (q : Fin 4) (l : Fin 2) : Bool :=
  F4.any fun p => decide (p ≠ 0) && reach δ p && decide (firstIn δ p = 2 * q.val + l.val)

/-- Canonical weight table: zero on tree edges and on unreachable rows, first nonzero entry equal to 1. -/
def canon (δ : Fin 4 → Fin 2 → Fin 4) (a : Fin 4 → Fin 2 → Fin 5) : Bool :=
  (F4.all fun q => F2.all fun l => (!isTree δ q l && reach δ q) || decide (a q l = 0)) &&
  (((List.range 8).map fun i => a ⟨i / 2 % 4, Nat.mod_lt _ (by decide)⟩ ⟨i % 2, Nat.mod_lt _ (by decide)⟩).find?
      (fun x => decide (x ≠ 0)) |>.all fun x => decide (x = 1))

/-- The basis vector `e_j`. -/
def ev4 (j : Fin 4) : Fin 4 → Fin P := fun q => if q = j then 1 else 0

/-- For one weight table: the character sum is nonzero for every final weight `f`. -/
def checkA4 (N : Nat) (δ : Fin 4 → Fin 2 → Fin 4) (a : Fin 4 → Fin 2 → Fin 5) : Bool :=
  let y : Fin 4 → Fin 2 → Fin P := fun q l => zt (a q l)
  let t0 := total (s := 3) δ y (ev4 0) N
  let t1 := total (s := 3) δ y (ev4 1) N
  let t2 := total (s := 3) δ y (ev4 2) N
  let t3 := total (s := 3) δ y (ev4 3) N
  F5.all fun f0 => F5.all fun f1 => F5.all fun f2 => F5.all fun f3 =>
    zt f0 * t0 + zt f1 * t1 + zt f2 * t2 + zt f3 * t3 != 0

/-- Bit `i` of the zero mask: slot `i = 2q + l` must carry weight 0 (tree edge or unreachable row). -/
def zmask (δ : Fin 4 → Fin 2 → Fin 4) : Nat :=
  (List.range 8).foldr (fun i m => 2 * m + (if (!isTree δ ⟨i / 2 % 4, Nat.mod_lt _ (by decide)⟩ ⟨i % 2, Nat.mod_lt _ (by decide)⟩
    && reach δ ⟨i / 2 % 4, Nat.mod_lt _ (by decide)⟩) then 0 else 1)) 0

/-- The digits allowed in slot `i` by the mask `m`. -/
def digs (m i : Nat) : List (Fin 5) := if (m / 2 ^ i) % 2 == 1 then [0] else F5

/-- First nonzero entry equal to 1 (or all entries zero). -/
def firstOne : List (Fin 5) → Bool
  | [] => true
  | x :: l => if x = 0 then firstOne l else x == 1

/-- A weight table from its eight entries, slot `2q + l`. -/
def mk8 {α : Type} (x0 x1 x2 x3 x4 x5 x6 x7 : α) : Fin 4 → Fin 2 → α :=
  fun q l => if q = 0 then (if l = 0 then x0 else x1) else if q = 1 then (if l = 0 then x2 else x3)
    else if q = 2 then (if l = 0 then x4 else x5) else (if l = 0 then x6 else x7)

/-- For one transition table (by code): every canonical weight table passes. -/
def checkD4 (N : Nat) (c : Nat) : Bool :=
  let δ := dOf c
  !normal δ || (let m := zmask δ
    (digs m 0).all fun x0 => (digs m 1).all fun x1 => (digs m 2).all fun x2 => (digs m 3).all fun x3 =>
    (digs m 4).all fun x4 => (digs m 5).all fun x5 => (digs m 6).all fun x6 => (digs m 7).all fun x7 =>
      !firstOne [x0, x1, x2, x3, x4, x5, x6, x7] || checkA4 N δ (mk8 x0 x1 x2 x3 x4 x5 x6 x7))

/-- The checker on the codes `lo, …, lo + len - 1`. -/
def checkR4 (N lo len : Nat) : Bool := (List.range len).all fun i => checkD4 N (lo + i)

/-- Number of codes in the range whose table fails (sanity checks at small `N`). -/
def zeros4 (N lo len : Nat) : Nat := ((List.range len).filter fun i => !checkD4 N (lo + i)).length

end CrankFast
