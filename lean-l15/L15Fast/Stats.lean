import L15Fast.Gen
/-! # L15: the fifteen base statistics

A partition is a nonincreasing list `λ₁ ≥ λ₂ ≥ … ≥ λ_ℓ` of positive integers. The statistics are read in one pass
from the largest part, with the 0-based index `i` of the part; `St` is the state of the pass, `step` adds the part
`p` at index `i = s.l`, `vec` returns the fifteen statistics as integers, in the order of `scripts/k13/p15dump.c`
(kind `core`):

`S = (crank, ℓ, λ₁, durfee, ω, distinct, BG, odd, n(λ), Σλᵢ², c₀, c₁, c₂, c₃, ℓ(κ))`

* `ω` = number of parts equal to 1, `μ` = number of parts `> ω`, crank = `λ₁` if `ω = 0`, else `μ − ω`;
* durfee = `#{i : λᵢ ≥ i + 1}` (0-based `i`), the side of the Durfee square;
* distinct = number of indices `i` with `i = 0` or `λᵢ ≠ λᵢ₋₁` (the number of distinct parts);
* BG = `Σ_{λᵢ odd} (−1)^i`, odd = number of odd parts, `n(λ) = Σ i·λᵢ`, `Σ λᵢ²`;
* the 5-core `κ` by the abacus with `B = 5⌈ℓ/5⌉` beads `βᵢ = λᵢ − i + B` (1-based `i ≤ B`, `λᵢ = 0` for `i > ℓ`):
  `cnt r = #{i : βᵢ ≡ r (mod 5)}`, charges `c_r = cnt r − B/5` (`r = 0..3`), and `ℓ(κ) = B − min_r (5·cnt r + r)`
  (the beads of the core abacus above its first empty position). -/
namespace L15

structure St where
  l : Nat
  top : Nat
  om : Nat
  d : Nat
  dist : Nat
  pr : Nat
  odd : Nat
  bgp : Nat
  bgn : Nat
  nl : Nat
  sq : Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat

def st0 : St := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- `[b]` as `0`/`1`. -/
@[inline] def ind (b : Bool) : Nat := if b then 1 else 0

/-- Add the part `p` at the 0-based index `i = s.l`; `(p + 4i + 4) % 5 = βᵢ₊₁ mod 5` since `5 ∣ B`. -/
@[inline] def step (s : St) (p : Nat) : St :=
  let i := s.l
  let r := (p + 4 * i + 4) % 5
  { l := i + 1, top := if i = 0 then p else s.top, om := s.om + ind (p == 1), d := s.d + ind (i + 1 ≤ p),
    dist := s.dist + ind (p != s.pr), pr := p, odd := s.odd + p % 2,
    bgp := s.bgp + ind (p % 2 == 1 && i % 2 == 0), bgn := s.bgn + ind (p % 2 == 1 && i % 2 == 1),
    nl := s.nl + i * p, sq := s.sq + p * p,
    c0 := s.c0 + ind (r == 0), c1 := s.c1 + ind (r == 1), c2 := s.c2 + ind (r == 2), c3 := s.c3 + ind (r == 3),
    c4 := s.c4 + ind (r == 4) }

/-- Beads of residue `r` among the padding values `0, 1, …, m − 1`. -/
@[inline] def padCnt (m r : Nat) : Nat := m / 5 + ind (r < m % 5)

/-- The fifteen statistics, from the final state and the parts (in any order: only `μ` reads them). -/
@[inline] def vec (s : St) (ys : List Nat) : Array Int :=
  let l := s.l
  let bB := if l = 0 then 5 else ((l + 4) / 5) * 5
  let m := bB - l
  let k0 := s.c0 + padCnt m 0
  let k1 := s.c1 + padCnt m 1
  let k2 := s.c2 + padCnt m 2
  let k3 := s.c3 + padCnt m 3
  let k4 := s.c4 + padCnt m 4
  let q : Int := bB / 5
  let kmin := min (min (min (5 * k0) (5 * k1 + 1)) (min (5 * k2 + 2) (5 * k3 + 3))) (5 * k4 + 4)
  let om := s.om
  let mu := ys.countP (fun y => decide (om < y))
  let crank : Int := if om = 0 then s.top else (mu : Int) - om
  #[crank, l, s.top, s.d, om, s.dist, (s.bgp : Int) - s.bgn, s.odd, s.nl, s.sq,
    (k0 : Int) - q, (k1 : Int) - q, (k2 : Int) - q, (k3 : Int) - q, (bB : Int) - kmin]

/-- The statistics of a partition `lam` (largest part first). -/
def S (lam : List Nat) : Array Int := vec (lam.foldl step st0) lam

end L15
