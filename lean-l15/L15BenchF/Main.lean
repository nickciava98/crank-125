import L15Fast2
import L15Fast3
open L15
def benchFft (D : Nat) : IO Unit := do
  let N := 5 ^ D
  let H := Array.ofFn (n := N) fun i => (i.val * i.val * 2654435761 + i.val ^ 3) % Qp
  let t0 ← IO.monoMsNow
  let T1 := fftIP Qp wp5 D H
  let c1 := T1.getD 12345 0 + T1.getD (N - 1) 0
  let t1 ← IO.monoMsNow
  IO.println s!"fftIP D={D} chk={c1} ms={t1 - t0}"
  let T2 := fft Qp wp5 D H
  let c2 := T2.getD 12345 0 + T2.getD (N - 1) 0
  let t2 ← IO.monoMsNow
  IO.println s!"fft   D={D} chk={c2} ms={t2 - t1}"
  let bad := (List.range N).filter (fun b => T1.getD b 0 != T2.getD b 0)
  IO.println s!"differences: {bad.length} H1={H.getD 1 0} T0={T1.getD 0 0} T1={T1.getD 1 0} T7={T1.getD 7 0} nz={(List.range N).countP (fun b => T1.getD b 0 != 0)}"

def bench5 (n : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let T := tables5 n dd5' [0, 1, 2] cs5
  let c := (T.getD 31 #[]).foldl (· + ·) 0
  let t1 ← IO.monoMsNow
  IO.println s!"tables5  n={n} chk={c} ms={t1 - t0}"
  let T2 := tables5F n dd5'.toArray (cs5.map List.toArray)
  let c2 := (T2.getD 31 #[]).foldl (· + ·) 0
  let t2 ← IO.monoMsNow
  IO.println s!"tables5F n={n} chk={c2} ms={t2 - t1}"

def benchG (n K : Nat) (old : Bool) : IO Unit := do
  let L := [0,0,0,0,0,0,0,0,0,0,0,1,3,1,0]
  let dd := [0,1,2,3,4,5,6,7,9,12,13,14]
  let t0 ← IO.monoMsNow
  let T := tables25F n ((Array.replicate K L).map List.toArray) ((Array.replicate K dd).map List.toArray)
  let Z := if old then (List.range K).flatMap fun t => (zerosOf (fftSafe Qp wp5 12 (T.getD t #[]))).map fun b => (t, b)
    else fftZeros K 0 T
  let t1 ← IO.monoMsNow
  IO.println s!"group n={n} K={K} old={old} zeros={Z.length} ms={t1 - t0}"

def memTest (N : Nat) (k : Nat) : IO Unit := do
  let a := Array.replicate N (0 : Nat)
  let a := if k ≥ 1 then a.modify 5 (· + 1) else a
  let b := if k ≥ 2 then a.map (· % 7) else a
  IO.println s!"mem N={N} k={k} {a.size} {b.getD 5 0}"

def memT (n K : Nat) (g : Bool) : IO Unit := do
  let L := [0,0,0,0,0,0,0,0,0,0,0,1,3,1,0]
  let dd := [0,1,2,3,4,5,6,7,9,12,13,14]
  let Ls := (Array.replicate K L).map List.toArray
  let dds := (Array.replicate K dd).map List.toArray
  let T := if g then tables25G n (5 ^ (dd.length)) Ls dds else tables25F n Ls dds
  IO.println s!"memT n={n} K={K} g={g} {(T.getD 0 #[]).getD 7 0}"

def main2 (n : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let c := foldGen step (fun _ _ acc => acc + 1) n n n st0 [] 0
  let t1 ← IO.monoMsNow
  IO.println s!"count={c} ms={t1 - t0}"
  let c2 := foldGen step (fun s ys acc => acc + (vec s ys).size) n n n st0 [] 0
  let t2 ← IO.monoMsNow
  IO.println s!"vec={c2} ms={t2 - t1}"
  let c3 := foldGen step (fun s ys acc => acc + (res25 (vec s ys)).getD 3 0) n n n st0 [] 0
  let t3 ← IO.monoMsNow
  IO.println s!"res25={c3} ms={t3 - t2}"

/-- Tables only: old `tables25` against `tables25F` on `K` copies of one line; prints a checksum of each. -/
def main (args : List String) : IO Unit := do
  let n := args.head!.toNat!
  let K := (args.getD 1 "1").toNat!
  let mode := args.getD 2 "both"
  let L := [0,0,0,0,0,0,0,0,0,0,0,1,3,1,0]
  let dd := [0,1,2,3,4,5,6,7,9,12,13,14]
  let Ls := Array.replicate K L
  let dds := Array.replicate K dd
  if mode == "prof" then main2 n; return
  if mode == "fft" then benchFft n; return
  if mode == "t5" then bench5 n; return
  if mode == "tF" then memT n (args.getD 1 "1").toNat! false; return
  if mode == "tG" then memT n (args.getD 1 "1").toNat! true; return
  if mode == "mem" then memTest n (args.getD 1 "0").toNat!; return
  if mode == "g" then benchG n (args.getD 1 "1").toNat! false; return
  if mode == "gold" then benchG n (args.getD 1 "1").toNat! true; return
  if mode != "new" then
    let t0 ← IO.monoMsNow
    let T := tables25 n Ls dds
    let s := (T.getD 0 #[]).foldl (· + ·) 0
    let t1 ← IO.monoMsNow
    IO.println s!"old n={n} K={K} sum={s} ms={t1 - t0}"
  if mode != "old" then
    let t0 ← IO.monoMsNow
    let T := tables25F n (Ls.map List.toArray) (dds.map List.toArray)
    let s := (T.getD 0 #[]).foldl (· + ·) 0
    let t1 ← IO.monoMsNow
    IO.println s!"new n={n} K={K} sum={s} ms={t1 - t0}"
