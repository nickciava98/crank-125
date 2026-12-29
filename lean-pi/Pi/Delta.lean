import Pi.Theta
/-! # Proposition Δ: the n-vectors of the 5-cores and the lattice `L`

A 5-core is given by its n-vector `c = (c₀, …, c₄)`, `Σ cᵢ = 0` (GKS 1990, Bijection 2), here `C4` with
`c₀ = -(c₁ + c₂ + c₃ + c₄)`; `size2 c = 2|κ| = 5 Σ cᵢ² + 2 Σ i cᵢ`, `lin c = Σ i cᵢ`, `quad c = Σ i² cᵢ`.
The map `toV c = (U, A, B, v)` is a bijection onto `L`, with `Q (toV c) = 8 (|κ| + 1)`, `quad c ≡ v` and
`lin c ≡ B (mod 5)`. Hence the signed count of the cores of a given size and class is a theta coefficient of `phiL`. -/
namespace Pi

open Finset

structure C4 where
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
deriving DecidableEq

def size2 (m : C4) : ℤ :=
  5 * ((m.c1 + m.c2 + m.c3 + m.c4) ^ 2 + m.c1 ^ 2 + m.c2 ^ 2 + m.c3 ^ 2 + m.c4 ^ 2) +
    2 * (m.c1 + 2 * m.c2 + 3 * m.c3 + 4 * m.c4)

def lin (m : C4) : ℤ := m.c1 + 2 * m.c2 + 3 * m.c3 + 4 * m.c4

def quad (m : C4) : ℤ := m.c1 + 4 * m.c2 + 9 * m.c3 + 16 * m.c4

/-- `(U, A, B, v)` of Proposition Δ. -/
def toV (m : C4) : V :=
  ⟨5 * (m.c1 + m.c2 + m.c3 + m.c4) + 2, 3 * m.c1 + m.c2 - m.c3 - 3 * m.c4 - 2,
    m.c1 - 3 * m.c2 + 3 * m.c3 - m.c4, m.c1 + m.c4 - m.c2 - m.c3⟩

/-- The inverse of `toV` on `L`. -/
def ofV (y : V) : C4 :=
  ⟨(y.a + 5 * y.d + 3 * y.b + y.c + 4) / 20, (y.a - 5 * y.d + y.b - 3 * y.c) / 20,
    (y.a - 5 * y.d - y.b + 3 * y.c - 4) / 20, (y.a + 5 * y.d - 3 * y.b - y.c - 8) / 20⟩

/-- The class `r` of `L`: `U ≡ 2`, `A ≡ 3 - 2r`, `B ≡ r (mod 5)`, one parity, `A + B + v - U ≡ 0 (mod 4)`. -/
def inLr (r : ℤ) (y : V) : Prop :=
  (y.a - 2) % 5 = 0 ∧ (y.b - 3 + 2 * r) % 5 = 0 ∧ (y.c - r) % 5 = 0 ∧ y.a % 2 = y.b % 2 ∧
    y.b % 2 = y.c % 2 ∧ y.c % 2 = y.d % 2 ∧ (y.b + y.c + y.d - y.a) % 4 = 0

instance (r : ℤ) (y : V) : Decidable (inLr r y) := by unfold inLr; infer_instance

theorem Q_toV (m : C4) : Q (toV m) = 4 * size2 m + 8 := by
  simp only [Q, toV, size2]; ring

theorem inLr_toV (m : C4) (r : ℤ) (h : (lin m - r) % 5 = 0) : inLr r (toV m) := by
  simp only [inLr, toV, lin] at h ⊢
  omega

theorem ofV_toV (m : C4) : ofV (toV m) = m := by
  obtain ⟨c1, c2, c3, c4⟩ := m
  simp only [ofV, toV, C4.mk.injEq]
  omega

theorem toV_ofV {r : ℤ} {y : V} (h : inLr r y) : toV (ofV y) = y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e1 : 20 * ((y.a + 5 * y.d + 3 * y.b + y.c + 4) / 20) = y.a + 5 * y.d + 3 * y.b + y.c + 4 := by omega
  have e2 : 20 * ((y.a - 5 * y.d + y.b - 3 * y.c) / 20) = y.a - 5 * y.d + y.b - 3 * y.c := by omega
  have e3 : 20 * ((y.a - 5 * y.d - y.b + 3 * y.c - 4) / 20) = y.a - 5 * y.d - y.b + 3 * y.c - 4 := by omega
  have e4 : 20 * ((y.a + 5 * y.d - 3 * y.b - y.c - 8) / 20) = y.a + 5 * y.d - 3 * y.b - y.c - 8 := by omega
  simp only [toV, ofV]
  generalize (y.a + 5 * y.d + 3 * y.b + y.c + 4) / 20 = x1 at e1 ⊢
  generalize (y.a - 5 * y.d + y.b - 3 * y.c) / 20 = x2 at e2 ⊢
  generalize (y.a - 5 * y.d - y.b + 3 * y.c - 4) / 20 = x3 at e3 ⊢
  generalize (y.a + 5 * y.d - 3 * y.b - y.c - 8) / 20 = x4 at e4 ⊢
  ext <;> simp only <;> omega

theorem lin_ofV {r : ℤ} {y : V} (h : inLr r y) : (lin (ofV y) - r) % 5 = 0 := by
  have e := toV_ofV h
  simp only [inLr] at h
  have hc : (toV (ofV y)).c = y.c := by rw [e]
  simp only [toV, lin] at hc ⊢
  omega

theorem quad_mod (m : C4) : quad m % 5 = (toV m).d % 5 := by
  simp only [quad, toV]; omega

/-- The signed weight of the classes `pa` (`+1`) and `na` (`-1`) of `Q(c) mod 5`. -/
def wt (pa na t : ℤ) : ℤ := if t % 5 = pa then 1 else if t % 5 = na then -1 else 0

theorem m20_5a (t c : ℤ) : (t % 20 - c) % 5 = (t - c) % 5 := by omega
theorem m20_5b (t c d : ℤ) : (t % 20 - c + d) % 5 = (t - c + d) % 5 := by omega
theorem m20_5 (t : ℤ) : t % 20 % 5 = t % 5 := by omega
theorem m20_2 (t : ℤ) : t % 20 % 2 = t % 2 := by omega
theorem m20_4 (a b c d : ℤ) : (b % 20 + c % 20 + d % 20 - a % 20) % 4 = (b + c + d - a) % 4 := by omega

theorem phiL_eq (r pa na : ℤ) (y : V) : phiL r pa na y = if inLr r y then wt pa na y.d else 0 := by
  simp only [phiL, phiLr, m20_5a, m20_5b, m20_5, m20_2, m20_4]
  by_cases hL : inLr r y
  · rw [if_pos hL]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hL
    simp [h1, h2, h3, h4, h5, h6, h7, wt]
  · rw [if_neg hL]
    simp only [inLr, not_and_or] at hL
    rcases hL with h | h | h | h | h | h | h <;> simp [h]

/-- The n-vectors in a box that contains every core of the given size (`core_mem_box`). -/
def coreSet (N r : ℤ) : Finset C4 :=
  ((Icc (-(N + 2)) (N + 2) ×ˢ Icc (-(N + 2)) (N + 2) ×ˢ Icc (-(N + 2)) (N + 2) ×ˢ Icc (-(N + 2)) (N + 2)).image
    (fun t : ℤ × ℤ × ℤ × ℤ => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ : C4))).filter (fun m => 4 * size2 m + 8 = N ∧ (lin m - r) % 5 = 0)

/-- Every n-vector with `4 size2 + 8 = N` is in the box of `coreSet`. -/
theorem core_mem_box {m : C4} {N : ℤ} (h : 4 * size2 m + 8 = N) :
    -(N + 2) ≤ m.c1 ∧ m.c1 ≤ N + 2 ∧ -(N + 2) ≤ m.c2 ∧ m.c2 ≤ N + 2 ∧ -(N + 2) ≤ m.c3 ∧ m.c3 ≤ N + 2 ∧
      -(N + 2) ≤ m.c4 ∧ m.c4 ≤ N + 2 := by
  have hy : toV m ∈ sphere N := mem_sphere.2 (by rw [Q_toV, h])
  have hb := (mem_filter.1 hy).1
  obtain ⟨t, ht, et⟩ := mem_image.1 hb
  simp only [mem_product, mem_Icc] at ht
  have e := ofV_toV m
  rw [← et] at e
  rw [← e]
  simp only [ofV, ofTuple]
  omega

theorem mem_coreSet {N r : ℤ} {m : C4} : m ∈ coreSet N r ↔ 4 * size2 m + 8 = N ∧ (lin m - r) % 5 = 0 := by
  constructor
  · intro h; exact (mem_filter.1 h).2
  · intro h
    refine mem_filter.2 ⟨mem_image.2 ⟨(m.c1, m.c2, m.c3, m.c4), ?_, rfl⟩, h⟩
    have := core_mem_box h.1
    simp only [mem_product, mem_Icc]
    omega

/-- **Proposition Δ (counting form).** The signed count, by `Q(c) mod 5`, of the 5-cores with `8(|κ| + 1) = N`
and `Σ i cᵢ ≡ r (mod 5)` is the `N`-th theta coefficient of `phiL`. -/
theorem cores_eq_theta (N r pa na : ℤ) :
    ∑ m ∈ coreSet N r, wt pa na (quad m) = theta N (phiL r pa na) := by
  have : theta N (phiL r pa na) = ∑ y ∈ (sphere N).filter (inLr r), wt pa na y.d := by
    unfold theta
    rw [sum_filter]
    exact sum_congr rfl fun y _ => phiL_eq r pa na y
  rw [this]
  refine sum_nbij' toV ofV ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_coreSet] at hm
    simp only [mem_filter, mem_sphere]
    exact ⟨by rw [Q_toV, hm.1], inLr_toV m r hm.2⟩
  · intro y hy
    simp only [mem_filter, mem_sphere] at hy
    rw [mem_coreSet]
    refine ⟨?_, lin_ofV hy.2⟩
    have := Q_toV (ofV y)
    rw [toV_ofV hy.2, hy.1] at this
    omega
  · intro m _
    exact ofV_toV m
  · intro y hy
    simp only [mem_filter] at hy
    exact toV_ofV hy.2
  · intro m _
    simp only [wt, quad_mod]

end Pi
