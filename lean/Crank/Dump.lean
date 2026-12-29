import Crank.Defs
open Crank
def line (w : List ℕ) (v : ℕ) : String := String.join (w.map toString) ++ " " ++ toString v ++ "\n"
def dump (k : ℕ) : String := String.join ((E k).map (fun x => line x (s k x)))
def main (args : List String) : IO Unit := do
  let k := args.head!.toNat!
  IO.print (dump k)
