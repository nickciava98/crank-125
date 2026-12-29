/-! # L15: the generator of the partitions of `n` and its fold

`gen f rem maxp` lists the nonincreasing lists of positive integers `≤ maxp` with sum `rem` (fuel `f ≥ rem`),
largest part first. `foldGen` runs a state machine along the same recursion without building the lists; the
correctness theorem `foldGen_eq` (in `L15.Gen`) says it equals a fold over `gen`. -/
namespace L15

/-- The loop over the next part `p+1, p, …, 1`, given the generator `g` for the remainder. -/
def loopL (g : Nat → Nat → List (List Nat)) (rem : Nat) : Nat → List (List Nat)
  | 0 => []
  | p + 1 => (g (rem - (p + 1)) (p + 1)).map (List.cons (p + 1)) ++ loopL g rem p

/-- Nonincreasing lists of positive integers `≤ maxp` with sum `rem` (complete when the fuel is `≥ rem`). -/
def gen : Nat → Nat → Nat → List (List Nat)
  | 0, rem, _ => if rem = 0 then [[]] else []
  | f + 1, rem, maxp => if rem = 0 then [[]] else loopL (gen f) rem (min rem maxp)

/-- The fold loop over the next part. -/
@[specialize] def foldLoop {σ α : Type} (step : σ → Nat → σ) (go : Nat → Nat → σ → List Nat → α → α)
    (rem : Nat) (s : σ) (ys : List Nat) : Nat → α → α
  | 0, acc => acc
  | p + 1, acc => foldLoop step go rem s ys p (go (rem - (p + 1)) (p + 1) (step s (p + 1)) ((p + 1) :: ys) acc)

/-- Fold of `leaf` over the partitions, carrying the state `step` and the reversed prefix `ys`. -/
@[specialize] def foldGen {σ α : Type} (step : σ → Nat → σ) (leaf : σ → List Nat → α → α) :
    Nat → Nat → Nat → σ → List Nat → α → α
  | 0, rem, _, s, ys, acc => if rem = 0 then leaf s ys acc else acc
  | f + 1, rem, maxp, s, ys, acc =>
    if rem = 0 then leaf s ys acc else foldLoop step (foldGen step leaf f) rem s ys (min rem maxp) acc

end L15
