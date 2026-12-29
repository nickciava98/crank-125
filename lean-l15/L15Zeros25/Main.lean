import L15Fast
open L15
/-- Level-25 zeros of the lines `i0 ≤ i < i1` (the computation of `cert25line`): one table of 5^12 per line.
Arguments: n, lines file (`L|dd` per line, comma separated), i0, i1, output file (appended, `i,b` per zero). -/
def main (args : List String) : IO Unit := do
  let n := args.head!.toNat!
  let rows := ((← IO.FS.readFile (args.getD 1 "lines.txt")).splitOn "\n").filter (· ≠ "")
  let parse (s : String) : List Nat := (s.splitOn ",").map String.toNat!
  let i0 := (args.getD 2 "0").toNat!
  let i1 := (args.getD 3 "1").toNat!
  let outF := args.getD 4 "zeros25.txt"
  for i in [i0:i1] do
    let parts := (rows.getD i "").splitOn "|"
    let L := parse (parts.getD 0 "")
    let dd := parse (parts.getD 1 "")
    let t0 ← IO.monoMsNow
    let H := (tables25 n #[L] #[dd]).getD 0 #[]
    let t1 ← IO.monoMsNow
    let F := fft Qp wp5 12 H
    let zs := zerosOf F
    let t2 ← IO.monoMsNow
    let h ← IO.FS.Handle.mk outF .append
    for b in zs do h.putStrLn s!"{i},{b}"
    h.flush
    IO.println s!"n={n} line={i} zeros={zs.length} ms_table={t1 - t0} ms_fft={t2 - t1}"
