import Pi.Delta
/-! # Proposition C (1): the conjugation of the 5-cores

On n-vectors, conjugation of the core is `cᵢ ↦ -c_{4-i}`. It keeps `size2` and `lin = Σ i cᵢ`, and sends
`quad = Σ i² cᵢ` to `8 lin - quad`; hence `N_{r,v} = N_{r,3r-v}` for the counts of the cores of a size with
`Σ i cᵢ ≡ r` and `Q(c) ≡ v (mod 5)`. -/
namespace Pi

open Finset

/-- `(c₀, …, c₄) ↦ (-c₄, …, -c₀)`, with `c₀ = -(c₁ + c₂ + c₃ + c₄)`. -/
def conj (m : C4) : C4 := ⟨-m.c3, -m.c2, -m.c1, m.c1 + m.c2 + m.c3 + m.c4⟩

theorem conj_conj (m : C4) : conj (conj m) = m := by
  obtain ⟨c1, c2, c3, c4⟩ := m
  simp only [conj, C4.mk.injEq]
  omega

theorem size2_conj (m : C4) : size2 (conj m) = size2 m := by
  simp only [size2, conj]; ring

theorem lin_conj (m : C4) : lin (conj m) = lin m := by
  simp only [lin, conj]; ring

theorem quad_conj (m : C4) : quad (conj m) = 8 * lin m - quad m := by
  simp only [quad, lin, conj]; ring

theorem conj_mem {N r : ℤ} {m : C4} (h : m ∈ coreSet N r) : conj m ∈ coreSet N r := by
  rw [mem_coreSet] at h ⊢
  rw [size2_conj, lin_conj]
  exact h

/-- **Proposition C (1).** For every weight `f` of `Q(c) mod 5`, the count over the cores of a size and class `r`
is unchanged by `v ↦ 3r - v`: `N_{r,v} = N_{r,3r-v}`. -/
theorem cores_conj (N r : ℤ) (f : ℤ → ℤ) :
    ∑ m ∈ coreSet N r, f (quad m % 5) = ∑ m ∈ coreSet N r, f ((3 * r - quad m) % 5) := by
  refine sum_nbij' conj conj (fun m hm => conj_mem hm) (fun m hm => conj_mem hm)
    (fun m _ => conj_conj m) (fun m _ => conj_conj m) ?_
  intro m hm
  rw [mem_coreSet] at hm
  rw [quad_conj]
  have h2 := hm.2
  have : (3 * r - (8 * lin m - quad m)) % 5 = quad m % 5 := by omega
  rw [this]

end Pi
