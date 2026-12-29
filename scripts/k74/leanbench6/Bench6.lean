import CrankFast.A6
open CrankFast

def xr (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); s ^^^ (s <<< 17)

def main (args : List String) : IO Unit := do
  let T := args[0]!.toNat!
  let mode := args.length
  let mut seed : UInt64 := 88172645463325252
  let mut tot := 0
  let t0 ← IO.monoMsNow
  for _ in [0:T] do
    let mut d : Array Nat := Array.replicate 12 0
    let mut a : Array Nat := Array.replicate 12 0
    for i in [0:12] do
      seed := xr seed; d := d.set! i (seed.toNat % 6)
      seed := xr seed; a := a.set! i (seed.toNat % 5)
    let δ : Fin 6 → Fin 2 → Fin 6 := fun q l => Fin.ofNat 6 d[2*q.1+l.1]!
    let c : Fin 6 → Fin 2 → Fin 5 := fun q l => Fin.ofNat 5 a[2*q.1+l.1]!
    if mode > 1 then
      tot := tot + ((counts (s := 5) 124 δ c)[0].x0.toNat % 2)
    else
      if !(prefOK (s := 5) 124 δ c) then tot := tot + 1
  let t1 ← IO.monoMsNow
  IO.println s!"tables={T} fail/aux={tot} {(t1 - t0).toFloat * 1000 / T.toFloat} us per table"
