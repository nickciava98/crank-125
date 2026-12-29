import L15Fast
open L15
/-- Level 25 test: one line, its 12 DFT coordinates; prints a few entries `T[b]`. -/
def main (args : List String) : IO Unit := do
  let n := args.head!.toNat!
  let L := (args.getD 1 "").splitOn "," |>.map String.toNat!
  let dd := (args.getD 2 "").splitOn "," |>.map String.toNat!
  let t0 ← IO.monoMsNow
  let tabs := tables25 n #[L] #[dd]
  let t1 ← IO.monoMsNow
  let T := fft Qp wp5 12 (tabs.getD 0 #[])
  let t2 ← IO.monoMsNow
  let z := zerosOf T
  IO.println s!"n={n} zeros={z.length} ms_table={t1 - t0} ms_fft={t2 - t1}"
  for b in [0, 1, 7, 12345, 98765432, 244140624] do
    IO.println s!"T[{b}] = {T.getD b 0}"
