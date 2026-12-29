import GFast.Defs
open GF
def main (args : List String) : IO Unit := do
  let n := args.head!.toNat!
  let k := (args.getD 1 "1").toNat!
  let K := mkCtx n 268430251 156922081
  let xs := ((zeros1 K).drop (k * 15)).take 15
  let t0 ← IO.monoMsNow
  let mut tot := 0
  for x in xs do
    tot := tot + (zeros2 K x).length
  IO.println s!"part {k}: {xs.length} x, {tot} level-2 zeros [{(← IO.monoMsNow) - t0} ms]"
