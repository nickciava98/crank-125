import PiFast
open Pi
/-- Negative controls: a tampered certificate must fail `certOK`. -/
def tamper (rels : List (V × Int)) : List (V × Int) :=
  match rels with
  | [] => []
  | (a, c) :: rest => (a, c + 1) :: rest
def main : IO Unit := do
  let t0 ← IO.monoMsNow
  IO.println s!"r3H vero: {certOK 3 true rels3H}"
  IO.println s!"r3H con un coefficiente cambiato: {certOK 3 true (tamper rels3H)}"
  IO.println s!"r3H senza l'ultima relazione: {certOK 3 true rels3H.dropLast}"
  IO.println s!"r3H con i dati di r3G (vuoti): {certOK 3 true rels3G}"
  IO.println s!"r3G con il segno di H: {certOK 3 false rels3H}"
  let t1 ← IO.monoMsNow
  IO.println s!"ms {t1 - t0}"
