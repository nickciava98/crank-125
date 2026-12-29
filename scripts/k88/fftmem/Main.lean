import F
open L15
def Qp : Nat := 2147483629
@[noinline] def mk (N : Nat) : Array Nat := Array.ofFn (n := N) fun i => (i.val * 7919) % Qp
def main (args : List String) : IO Unit := do
  let D := args.head!.toNat!
  let mode := args.getD 1 "ip"
  let wp := #[1, 2, 4, 8, 16]
  let t0 ← IO.monoMsNow
  let T := if mode == "ip" then fftIP Qp wp D (mk (5 ^ D))
    else if mode == "ax" then axisLoop Qp wp 1 (5 ^ (D - 1)) 0 (mk (5 ^ D))
    else if mode == "g1" then grp5 Qp wp 1 0 (mk (5 ^ D))
    else if mode == "go1" then fftIPgo Qp wp D 1 (mk (5 ^ D))
    else if mode == "go2" then fftIPgo Qp wp D 2 (mk (5 ^ D))
    else if mode == "axs" then axisLoop Qp wp (5 ^ (D - 1)) (5 ^ (D - 1)) 0 (mk (5 ^ D))
    else if mode == "lp" then fftIPloop Qp wp D D 0 ((mk (5 ^ D)).map (· % Qp))
    else if mode == "map" then (mk (5 ^ D)).map (· % Qp)
    else mk (5 ^ D)
  IO.println s!"{mode} D={D} {T.getD 7 0} ms={(← IO.monoMsNow) - t0}"
