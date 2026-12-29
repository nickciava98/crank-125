import CrankFast.AutoK4
import CrankFast.AutoR
/-! # The checker for four states, read from the right (core only, precompiled)

As `CrankFast.checkD4`, with the transposed programme `totalR` (the statistic read on the reversed words). -/
namespace CrankFast

/-- For one weight table: the character sum on the reversed words is nonzero for every final weight `f`. -/
def checkA4R (N : Nat) (δ : Fin 4 → Fin 2 → Fin 4) (a : Fin 4 → Fin 2 → Fin 5) : Bool :=
  let y : Fin 4 → Fin 2 → Fin P := fun q l => zt (a q l)
  let t0 := totalR (s := 3) δ y (ev4 0) N
  let t1 := totalR (s := 3) δ y (ev4 1) N
  let t2 := totalR (s := 3) δ y (ev4 2) N
  let t3 := totalR (s := 3) δ y (ev4 3) N
  F5.all fun f0 => F5.all fun f1 => F5.all fun f2 => F5.all fun f3 =>
    zt f0 * t0 + zt f1 * t1 + zt f2 * t2 + zt f3 * t3 != 0

/-- For one transition table (by code): every canonical weight table passes, read from the right. -/
def checkD4R (N : Nat) (c : Nat) : Bool :=
  let δ := dOf c
  !normal δ || (let m := zmask δ
    (digs m 0).all fun x0 => (digs m 1).all fun x1 => (digs m 2).all fun x2 => (digs m 3).all fun x3 =>
    (digs m 4).all fun x4 => (digs m 5).all fun x5 => (digs m 6).all fun x6 => (digs m 7).all fun x7 =>
      !firstOne [x0, x1, x2, x3, x4, x5, x6, x7] || checkA4R N δ (mk8 x0 x1 x2 x3 x4 x5 x6 x7))

def checkR4R (N lo len : Nat) : Bool := (List.range len).all fun i => checkD4R N (lo + i)

def zeros4R (N lo len : Nat) : Nat := ((List.range len).filter fun i => !checkD4R N (lo + i)).length

end CrankFast
