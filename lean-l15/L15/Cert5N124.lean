import L15.Data124
import L15.Fast5
/-! # L15, level 5 at n = 124: the certificate (compiled code, `native_decide`)

`Z124`: the 22 zeros of the 32 reduced DFTs, read from the C run (`scripts/k13`, 550 zeros before the
reduction by `u₁`, `u₂`); `cert5` checks that every other entry is nonzero (run as `cert5F`: fast tables and in-place DFT, `cert5F_eq`). -/
namespace L15


theorem rel124 : relOK 124 = true := by native_decide

theorem cert124 : cert5 124 Z124 = true := by
  rw [← cert5F_eq]; native_decide

/-- **Level 5 at n = 124.** -/
theorem lev5_124 (a : Fin 15 → ℤ) (hE : Equi (sa a) (Pn 124)) :
    ∃ t < 32, ∃ v ∈ ([1, 2, 3, 4] : List ℕ), (t, bOf a (v : ℤ)) ∈ Z124 ∧
      ∀ k : Fin 15, (v : ℤ) * a k - (v : ℤ) * a 12 * u1 k - (v : ℤ) * a 13 * u2 k ≡
        alpha (cs5.getD t []) (bOf a v) k [ZMOD 5] :=
  lev5_final 124 rel124 Z124 cert124 a hE

end L15
