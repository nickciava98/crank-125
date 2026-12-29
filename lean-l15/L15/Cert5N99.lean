import L15.Data99
/-! # L15, level 5 at n = 99: the certificate (compiled code, `native_decide`)

`Z99`: the 23 zeros of the 32 reduced DFTs, read from the C run (`scripts/k13`, 575 zeros before the
reduction by `u₁`, `u₂`); `cert5` checks that every other entry is nonzero. -/
namespace L15


theorem rel99 : relOK 99 = true := by native_decide

theorem cert99 : cert5 99 Z99 = true := by native_decide

/-- **Level 5 at n = 99.** -/
theorem lev5_99 (a : Fin 15 → ℤ) (hE : Equi (sa a) (Pn 99)) :
    ∃ t < 32, ∃ v ∈ ([1, 2, 3, 4] : List ℕ), (t, bOf a (v : ℤ)) ∈ Z99 ∧
      ∀ k : Fin 15, (v : ℤ) * a k - (v : ℤ) * a 12 * u1 k - (v : ℤ) * a 13 * u2 k ≡
        alpha (cs5.getD t []) (bOf a v) k [ZMOD 5] :=
  lev5_final 99 rel99 Z99 cert99 a hE

end L15
