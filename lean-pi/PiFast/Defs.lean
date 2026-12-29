/-! # Theorem Π: weights, symmetry group and the finite check (no Mathlib, precompiled)

`V` is ℤ⁴ with the form `Q y = a² + b² + c² + 5 d²`. The weights `phiL`, `phiR` are the ones of
`scripts/k81/check_cert.py`; the relations use `n = (1, 1, 1, 1)`, `Q n = 8`. -/
namespace Pi

structure V where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

instance : Add V := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩

def Q (y : V) : Int := y.a * y.a + y.b * y.b + y.c * y.c + 5 * (y.d * y.d)

/-- `y + 80 w`. -/
def shift (y w : V) : V := ⟨y.a + 80 * w.a, y.b + 80 * w.b, y.c + 80 * w.c, y.d + 80 * w.d⟩

/-- Weight of the nuclei side on residues mod 20 (`phiL` of `check_cert.py`). -/
def phiLr (r pa na : Int) (U A B v : Int) : Int :=
  if (U - 2) % 5 != 0 || (A - 3 + 2 * r) % 5 != 0 || (B - r) % 5 != 0 then 0
  else if !(U % 2 == A % 2 && A % 2 == B % 2 && B % 2 == v % 2) || (A + B + v - U) % 4 != 0 then 0
  else if v % 5 == pa then 1 else if v % 5 == na then -1 else 0

def phiL (r pa na : Int) (y : V) : Int := phiLr r pa na (y.a % 20) (y.b % 20) (y.c % 20) (y.d % 20)

def eps1 (t a0 : Int) : Int :=
  if (t - a0) % 10 != 0 then 0 else if (t - a0) % 20 == 0 then 1 else -1

/-- Residues `a0` of the product side: `3` on the first `r` coordinates, `1` on the next `3 - r`, then `1` (H) or `3` (G). -/
def a0 (r : Nat) (isH : Bool) (i : Nat) : Int :=
  if i < 3 then (if i < r then 3 else 1) else (if isH then 1 else 3)

def phiR (r : Nat) (isH : Bool) (y : V) : Int :=
  eps1 (y.a % 20) (a0 r isH 0) * eps1 (y.b % 20) (a0 r isH 1) * eps1 (y.c % 20) (a0 r isH 2) *
    eps1 (y.d % 20) (a0 r isH 3)

/-- The classes `pa`, `na` and the sign `ε` (`classes` of `check_cert.py`). -/
def classes (r : Nat) (isH : Bool) : Int × Int × Int :=
  let v0 : Int := (4 * r) % 5
  if r ≤ 1 then
    (if isH then (v0, (v0 + 2) % 5, 1) else ((v0 + 1) % 5, (v0 + 2) % 5, 1))
  else
    (if isH then ((v0 + 1) % 5, (v0 + 2) % 5, if r == 2 then -1 else 1)
     else (v0, (v0 + 1) % 5, if r == 2 then -1 else 1))

def delta (r : Nat) (isH : Bool) (y : V) : Int :=
  match classes r isH with
  | (pa, na, e) => phiL r pa na y - e * phiR r isH y

/-! ## The sublattice `L = {B(y, n) ≡ 0 mod 4}`, the reflection `s` and the cosets `a + 20 L` -/

def Bn (y : V) : Int := y.a + y.b + y.c + 5 * y.d

/-- The reflection in `n = (1,1,1,1)`: `s y = y - (B(y,n)/4) n` (an isometry of `L`). -/
def refl (y : V) : V := let m := Bn y / 4; ⟨y.a - m, y.b - m, y.c - m, y.d - m⟩

/-- Indicator of `a + 20 L`: `y - a ∈ 20 ℤ⁴` and the quotient in `L` (`B ≡ Σ mod 4`, so `Σ (y - a) ≡ 0 mod 80`). -/
def ind (a y : V) : Int :=
  if (y.a - a.a) % 20 == 0 && (y.b - a.b) % 20 == 0 && (y.c - a.c) % 20 == 0 && (y.d - a.d) % 20 == 0 &&
      (y.a - a.a + (y.b - a.b) + (y.c - a.c) + (y.d - a.d)) % 80 == 0 then 1 else 0

/-- A relation `c · (1_{a + 20L} - 1_{s a + 20L})`. -/
def rel1 (ac : V × Int) (y : V) : Int := ac.2 * (ind ac.1 y - ind (refl ac.1) y)

def R (rels : List (V × Int)) (y : V) : Int := (rels.map fun ac => rel1 ac y).sum

/-! ## The group `G` of the 96 signed permutations of `y₁, y₂, y₃` and sign of `y₄` -/

structure SP where
  p0 : Fin 3
  p1 : Fin 3
  p2 : Fin 3
  s0 : Bool
  s1 : Bool
  s2 : Bool
  s3 : Bool
deriving DecidableEq, Repr

def get (y : V) : Fin 3 → Int
  | 0 => y.a
  | 1 => y.b
  | 2 => y.c

def sg (s : Bool) (t : Int) : Int := if s then -t else t

def act (g : SP) (y : V) : V :=
  ⟨sg g.s0 (get y g.p0), sg g.s1 (get y g.p1), sg g.s2 (get y g.p2), sg g.s3 y.d⟩

def pf (g : SP) : Fin 3 → Fin 3
  | 0 => g.p0
  | 1 => g.p1
  | 2 => g.p2

def sf (g : SP) : Fin 3 → Bool
  | 0 => g.s0
  | 1 => g.s1
  | 2 => g.s2

/-- `act (comp g h) = act g ∘ act h`. -/
def comp (g h : SP) : SP :=
  ⟨pf h g.p0, pf h g.p1, pf h g.p2, xor g.s0 (sf h g.p0), xor g.s1 (sf h g.p1), xor g.s2 (sf h g.p2),
    xor g.s3 h.s3⟩

def idSP : SP := ⟨0, 1, 2, false, false, false, false⟩

def perms : List (Fin 3 × Fin 3 × Fin 3) := [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

def bools : List Bool := [false, true]

def G : List SP :=
  perms.flatMap fun p => bools.flatMap fun s0 => bools.flatMap fun s1 => bools.flatMap fun s2 =>
    bools.map fun s3 => ⟨p.1, p.2.1, p.2.2, s0, s1, s2, s3⟩

/-- `Σ_{g ∈ G} f (g y)`. -/
def H (f : V → Int) (y : V) : Int := (G.map fun g => f (act g y)).sum

/-! ## The finite check on `D = {0 ≤ a ≤ b ≤ c ≤ 40, 0 ≤ d ≤ 40}` -/

def checkD (f₁ f₂ : V → Int) : Bool :=
  (List.range 41).all fun a => (List.range 41).all fun b => (List.range 41).all fun c =>
    (List.range 41).all fun d =>
      if a ≤ b && b ≤ c then
        let y : V := ⟨a, b, c, d⟩
        H f₁ y == H f₂ y
      else true

/-- The certificate of one identity: the relations lie in `L` and `Σ_g δ(g y) = Σ_g R(g y)` on `D`. -/
def certOK (r : Nat) (isH : Bool) (rels : List (V × Int)) : Bool :=
  rels.all (fun ac => Bn ac.1 % 4 == 0) && checkD (delta r isH) (R rels)

end Pi
