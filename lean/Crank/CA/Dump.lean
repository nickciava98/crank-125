import Crank.CA.Defs
import Std.Data.HashMap
/-! Impronte di `a05` §8 calcolate dalle definizioni Lean (`s` diretta, oppure una cella alla volta). -/
open Crank
open Crank.CA

def lineCA (w : List ℕ) (v : ℕ) : String := String.join (w.map toString) ++ " " ++ toString v ++ "\n"

/-- `s` chiamata parola per parola, come nell'enunciato. -/
def dumpDirect (z K t : ℕ) : String :=
  String.join ((CA.E (z * K + z - 1)).map fun x => lineCA x (s z K t (crankW t) x))

/-- Stessa uscita, con `comp` e `nonOrd` calcolati una volta per cella. -/
def dumpCells (z K t : ℕ) : String := Id.run do
  let n := z * K + z - 1
  let mut m : Std.HashMap (List ℕ) ℕ := {}
  let mut out : Array String := #[]
  for x in wordsOf n do
    if !ordered x then
      if !m.contains x then
        let C := cell z K x
        for (y, v) in (nonOrd C).zip (comp t (crankW t) C) do
          m := m.insert y v
      out := out.push (lineCA x (m.getD x 0))
  return String.join out.toList

def main (args : List String) : IO Unit := do
  match args with
  | [mode, z, K, t] =>
    let (z, K, t) := (z.toNat!, K.toNat!, t.toNat!)
    IO.print (if mode = "direct" then dumpDirect z K t else dumpCells z K t)
  | _ => IO.println "uso: direct|cells z K t"
