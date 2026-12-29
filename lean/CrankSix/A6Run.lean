import CrankSix.A6
import CrankSix.A6Facts
/-! # Automata with 6 states: the driver over the transition codes (precompiled)

`checkCode6 c`: if the table of code `c < 6^12` is in BFS normal form, every canonical weight table passes
`checkBoth 124` (prefilter, then the exact checks read from the left and from the right). -/
namespace CrankFast.A6Run
open CrankFast CrankFast.A6Norm

def checkCode6 (code : Nat) : Bool :=
  let δ := ofVec (toVec (dOf6 code))
  !normal6 δ || (canonList6 δ).all fun c => checkBoth (s := 5) 124 δ c

/-- `checkCode6` on the codes `lo, …, lo + len - 1` (tail recursive). -/
def checkRange6 (lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => checkCode6 lo && checkRange6 (lo + 1) len

/-- Number of normal tables in a range (for the split into parts). -/
def normalCount6 (lo len : Nat) : Nat := ((List.range len).filter fun i => normal6 (dOf6 (lo + i))).length

end CrankFast.A6Run
