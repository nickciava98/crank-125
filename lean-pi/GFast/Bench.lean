import GFast.Defs
open GF
def main (args : List String) : IO Unit := do
  let n := args.head!.toNat!
  let P1 := 268430251; let g1 := 156922081; let P2 := 268429751; let g2 := 261173060
  let K := mkCtx n P1 g1
  let K2 := mkCtx n P2 g2
  let t0 ← IO.monoMsNow
  let z1 := zeros1 K
  IO.println s!"n={n} cores {K.cl.toList.map List.length} level1 zeros {z1.length} T(0)≠0 {single K (tab 9 (fun _ => 0)) != 0} [{(← IO.monoMsNow) - t0} ms]"
  let nx := (args.getD 1 "3").toNat!
  for x in z1.take nx do
    let t1 ← IO.monoMsNow
    let z2 := zeros2 K x
    let t2 ← IO.monoMsNow
    let nz := (args.getD 2 "2").toNat!
    let ok := (z2.take nz).all (fun z => check3 K K2 z)
    let t3 ← IO.monoMsNow
    IO.println s!"x={x} level2 zeros {z2.length} [{t2 - t1} ms]; check3 on {min nz z2.length}: {ok} [{t3 - t2} ms]"
