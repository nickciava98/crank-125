import L15Fast
open L15
/-- Level 5 reduced by the relations: 32 chunk tables over the 10 coordinates `3..11, 14`. -/
def main (args : List String) : IO Unit := do
  let n := args.head!.toNat!
  let cs : Array (List Nat) := ((← IO.FS.readFile (args.getD 1 "chunks5.txt")).splitOn "\n").filter (· ≠ "")
    |>.map (fun l => (l.splitOn ",").map String.toNat!) |>.toArray
  let dd := [3, 4, 5, 6, 7, 8, 9, 10, 11, 14]
  let t0 ← IO.monoMsNow
  let tabs := tables5 n dd [0, 1, 2] cs
  IO.println s!"tables: {tabs.size}, sum of table 0 = {(tabs.getD 0 #[]).foldl (· + ·) 0 % Qp}"
  let t1 ← IO.monoMsNow
  let mut out := ""
  let mut nz := 0
  for t in [0:cs.size] do
    let T := fft Qp wp5 10 (tabs.getD t #[])
    for b in zerosOf T do
      nz := nz + 1
      let mut bb := (cs.getD t []) ++ List.replicate 12 0
      let mut q := b
      for k in [0:10] do
        bb := bb.set (dd.getD k 0) (q % 5); q := q / 5
      out := out ++ ",".intercalate (bb.map toString) ++ "\n"
  let t2 ← IO.monoMsNow
  IO.FS.writeFile (args.getD 2 "zeros5.txt") out
  IO.println s!"n={n} zeros={nz} ms_tables={t1 - t0} ms_fft={t2 - t1}"
