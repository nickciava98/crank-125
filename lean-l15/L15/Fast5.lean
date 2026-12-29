import Mathlib
import L15.Fast25
import L15Fast3
/-! # L15: the fast level-5 tables of `L15Fast3` are `tables5 · · [0, 1, 2] ·`; `cert5F = cert5` -/
namespace L15

theorem wt3F_eq (c : List ℕ) (v : Array ℤ) :
    wt3F c.toArray ((res25 v).getD 0 0 % 5) ((res25 v).getD 1 0 % 5) ((res25 v).getD 2 0 % 5) =
      wp5.getD (((List.zipWith (fun j x => x * r5 v j) [0, 1, 2] c).sum) % 5) 0 := by
  have h : ∀ k, (res25 v).getD k 0 % 5 = r5 v k := by
    intro k; rw [res25_getD]; simp only [r25, r5]; omega
  simp only [wt3F, h, toArray_getD]
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩ <;> simp [List.zipWith, Nat.add_assoc]

theorem tables5F_eq (n : ℕ) (dd : List ℕ) (cs : Array (List ℕ)) :
    tables5F n dd.toArray (cs.map List.toArray) = tables5 n dd [0, 1, 2] cs := by
  simp only [tables5F, tables5, Array.size_map, List.size_toArray, getD_map_toArray, ix12F_eq]
  congr 1
  funext s ys acc
  congr 1
  funext t
  simp only [wt3, wt3F_eq]

/-- `cert5` with the fast tables and the in-place DFT. -/
def cert5F (n : ℕ) (Z : List (ℕ × ℕ)) : Bool :=
  let tabs := tables5F n dd5'.toArray (cs5.map List.toArray)
  (List.range 32).all fun t =>
    let T := fftSafe Qp wp5 10 (tabs.getD t #[])
    (List.range (5 ^ 10)).all fun b => T.getD b 0 != 0 || Z.contains (t, b)

theorem cert5F_eq (n : ℕ) (Z : List (ℕ × ℕ)) : cert5F n Z = cert5 n Z := by
  simp only [cert5F, cert5, tables5F_eq, fftSafe_eq Qp w5 (by decide) wp5 wp5_spec w5_pow5]

end L15
