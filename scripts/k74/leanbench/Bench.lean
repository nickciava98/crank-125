/-! Banco di prova del nucleo veloce (conteggi di W_124 mod 2^62 per residuo, prefiltro su f). -/
namespace K6

def MK : Nat := 4611686018427387903
def M1 : Nat := 4611686018427387904
def Bnd : Nat := 2841940500

@[inline] def rot (j r : Nat) : Nat := if j + r ≥ 5 then j + r - 5 else j + r

/-- Conteggi per stato finale e residuo delle parole di peso N (lettura da sinistra, stato iniziale 0). -/
def wcounts (S N : Nat) (d a : Array Nat) : Array Nat := Id.run do
  let W := S * 5
  let mut u : Array Nat := Array.replicate ((N + 1) * W) 0
  u := u.set! 0 1
  for n in [1:N+1] do
    for q in [0:S] do
      for l in [0:2] do
        if l + 1 ≤ n then
          let m := n - (l + 1)
          let p := d[2*q+l]!
          let r := a[2*q+l]!
          for j in [0:5] do
            let src := m * W + q * 5 + j
            let dst := n * W + p * 5 + rot j r
            u := u.set! dst ((u[dst]! + u[src]!) &&& MK)
  return u.extract (N * W) ((N + 1) * W)

@[inline] def small (x : Nat) : Bool := x ≤ Bnd || x + Bnd ≥ M1

/-- G[(q*5 + j)*5 + k] = W_q[j-k] - W_q[-k] mod 2^62. -/
def gtab (S : Nat) (w : Array Nat) : Array Nat := Id.run do
  let mut g := Array.replicate (S * 25) 0
  for q in [0:S] do
    for j in [0:5] do
      for k in [0:5] do
        let x := w[q*5 + rot j (5 - k)]!
        let y := w[q*5 + rot 0 (5 - k)]!
        g := g.set! ((q*5 + j)*5 + k) ((x + M1 - y) &&& MK)
  return g

/-- Numero di f (f_0 = 0) che passano il prefiltro. -/
def passes (S : Nat) (g : Array Nat) : Nat :=
  let rec go (fuel q ps : Nat) (fs : List Nat) : Nat :=
    match fuel with
    | 0 =>
      if small ps then
        -- j = 2..4
        let fsA := (0 :: fs.reverse).toArray
        let ok := [2, 3, 4].all fun j =>
          small ((List.range S).foldl (fun t q' => (t + g[(q'*5 + j)*5 + fsA[q']!]!) &&& MK) 0)
        if ok then 1 else 0
      else 0
    | fuel + 1 =>
      (List.range 5).foldl (fun acc k => acc + go fuel (q + 1) ((ps + g[(q*5 + 1)*5 + k]!) &&& MK) (k :: fs)) 0
  go (S - 1) 1 g[(0*5 + 1)*5 + 0]! []


/-- Variante: due righe scorrevoli di UInt64 (W_{n-1}, W_{n-2}), indici precalcolati. -/
def wcountsU (S N : Nat) (d a : Array Nat) : Array UInt64 := Id.run do
  let W := S * 5
  let z : Array UInt64 := Array.replicate W 0
  let mut r2 : Array UInt64 := z      -- riga n-2
  let mut r1 : Array UInt64 := z.set! 0 1   -- riga n-1 (n = 0 all'inizio)
  -- tabella delle destinazioni: per (q,l,j) l'indice p*5 + rot j r
  let mut dst : Array Nat := Array.replicate (2 * W) 0
  for q in [0:S] do
    for l in [0:2] do
      for j in [0:5] do
        dst := dst.set! ((2*q+l)*5 + j) (d[2*q+l]! * 5 + rot j a[2*q+l]!)
  for n in [1:N+1] do
    let mut r0 : Array UInt64 := z
    for q in [0:S] do
      for j in [0:5] do
        let i0 := (2*q)*5 + j
        let t0 := dst[i0]!
        r0 := r0.set! t0 (r0[t0]! + r1[q*5+j]!)
        if n ≥ 2 then
          let t1 := dst[i0 + 5]!
          r0 := r0.set! t1 (r0[t1]! + r2[q*5+j]!)
    r2 := r1
    r1 := r0
  return r1

/-- Variante: due righe scorrevoli di Nat < 2^62 (scalari senza allocazione). -/
def wcountsN (S N : Nat) (d a : Array Nat) : Array Nat := Id.run do
  let W := S * 5
  let z : Array Nat := Array.replicate W 0
  let mut r2 : Array Nat := z
  let mut r1 : Array Nat := z.set! 0 1
  let mut dst : Array Nat := Array.replicate (2 * W) 0
  for q in [0:S] do
    for l in [0:2] do
      for j in [0:5] do
        dst := dst.set! ((2*q+l)*5 + j) (d[2*q+l]! * 5 + rot j a[2*q+l]!)
  for n in [1:N+1] do
    let mut r0 : Array Nat := z
    for i in [0:W] do
      let t0 := dst[2*i - i % 5]!
      r0 := r0.set! t0 ((r0[t0]! + r1[i]!) &&& MK)
      if n ≥ 2 then
        let t1 := dst[2*i - i % 5 + 5]!
        r0 := r0.set! t1 ((r0[t1]! + r2[i]!) &&& MK)
    r2 := r1
    r1 := r0
  return r1

structure V5 where
  (x0 x1 x2 x3 x4 : UInt64)
  deriving Inhabited

@[inline] def V5.add (u v : V5) : V5 := ⟨u.x0+v.x0, u.x1+v.x1, u.x2+v.x2, u.x3+v.x3, u.x4+v.x4⟩
/-- moltiplicazione per ζ^r: la componente j va in j + r. -/
@[inline] def V5.rot (u : V5) : Nat → V5
  | 0 => u
  | 1 => ⟨u.x4, u.x0, u.x1, u.x2, u.x3⟩
  | 2 => ⟨u.x3, u.x4, u.x0, u.x1, u.x2⟩
  | 3 => ⟨u.x2, u.x3, u.x4, u.x0, u.x1⟩
  | _ => ⟨u.x1, u.x2, u.x3, u.x4, u.x0⟩
def V5.z : V5 := ⟨0,0,0,0,0⟩

/-- Variante a vettori V5 per stato: una riga è un Array V5 di S elementi. -/
def wcountsV (S N : Nat) (d a : Array Nat) : Array V5 := Id.run do
  let z : Array V5 := Array.replicate S V5.z
  let mut r2 : Array V5 := z
  let mut r1 : Array V5 := z.set! 0 ⟨1,0,0,0,0⟩
  for n in [1:N+1] do
    let mut r0 : Array V5 := z
    for q in [0:S] do
      let p0 := d[2*q]!
      r0 := r0.set! p0 (r0[p0]!.add (r1[q]!.rot a[2*q]!))
      if n ≥ 2 then
        let p1 := d[2*q+1]!
        r0 := r0.set! p1 (r0[p1]!.add (r2[q]!.rot a[2*q+1]!))
    r2 := r1
    r1 := r0
  return r1

end K6

def xr (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); s ^^^ (s <<< 17)

def main (args : List String) : IO Unit := do
  let S := args[0]!.toNat!
  let T := args[1]!.toNat!
  let mut seed : UInt64 := 88172645463325252
  let mut tot := 0
  let mut dc := 0
  let t0 ← IO.monoMsNow
  for _ in [0:T] do
    let mut d := Array.replicate (2*S) 0
    let mut a := Array.replicate (2*S) 0
    for i in [0:2*S] do
      seed := xr seed; d := d.set! i (seed.toNat % S)
      seed := xr seed; a := a.set! i (seed.toNat % 5)
    let w := if args.length > 3 then #[] else K6.wcounts S 124 d a
    let np := if args.length > 5 then (K6.wcountsV S 124 d a)[0]!.x0.toNat % 2 else if args.length > 4 then (K6.wcountsN S 124 d a)[0]! % 2 else if args.length > 3 then (K6.wcountsU S 124 d a)[0]!.toNat % 2 else if args.length > 2 then w[0]! % 2 else K6.passes S (K6.gtab S w)
    tot := tot + np
    if np > 0 then dc := dc + 1
  let t1 ← IO.monoMsNow
  IO.println s!"S={S} prove={T} f che passano={tot} (delta,c) con un f={dc}, {(t1 - t0).toFloat * 1000 / T.toFloat} us per (delta,c)"
