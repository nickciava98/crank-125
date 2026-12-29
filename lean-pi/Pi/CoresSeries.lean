import Pi.CoresProd
import Pi.ThetaSeries
/-!
The signed counts of 5-cores as coefficients of the formal power series `x^{8(r+1)} P_H(x)` at the scale `x = X^40`:
the case `(r, H) = (0, H)` written out.
-/
namespace Pi
open Finset Polynomial Triple

/-- The dilation `F(X) ↦ F(X^c)` of a formal power series. -/
noncomputable def dil (c : ℕ) (F : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun N => if c ∣ N then PowerSeries.coeff (N / c) F else 0

lemma coeff_shift_dil {g : ℕ → ℤ[X]} (hg : Stab g) (s c : ℕ) (hc : 0 < c) (N K : ℕ) (hK : N ≤ K) :
    (X ^ s * expand ℤ c (g K)).coeff N = PowerSeries.coeff N (PowerSeries.X ^ s * dil c (lim g)) := by
  rw [Polynomial.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [dil, PowerSeries.coeff_mk, coeff_expand hc]
    split_ifs with h2
    · rw [coeff_lim hg (n := K) (by have := Nat.div_le_self (N - s) c; omega)]
    · rfl
  · rfl

lemma a0_0H : ∀ i, i < 4 → a0 0 true i = 1 := by decide

/-- **Signed 5-core counts of the identity `(0, H)` as coefficients of `X⁸·P_H(X⁴⁰)`**, with
`P_H = E(x⁵)³E(x²⁵)/(H(x)³H(x⁵))` the formal power series of `PHs_eq`. -/
theorem cores_series_0H (N : ℕ) :
    ∑ m ∈ coreSet N 0, wt (classes 0 true).1 (classes 0 true).2.1 (quad m)
      = (classes 0 true).2.2 * PowerSeries.coeff N (PowerSeries.X ^ 8 * dil 40 (PHs 0)) := by
  obtain ⟨b0, b1, b2, b3, e0, e1, e2, e3, h⟩ := cores_eq_prod_0H N
  have f0 : b0 = 1 := by have := a0_0H 0 (by norm_num); rw [e0] at this; exact_mod_cast this
  have f1 : b1 = 1 := by have := a0_0H 1 (by norm_num); rw [e1] at this; exact_mod_cast this
  have f2 : b2 = 1 := by have := a0_0H 2 (by norm_num); rw [e2] at this; exact_mod_cast this
  have f3 : b3 = 1 := by have := a0_0H 3 (by norm_num); rw [e3] at this; exact_mod_cast this
  subst f0 f1 f2 f3
  rw [prodJ_0H, Nat.cast_zero] at h
  rw [h]
  congr 1
  have s2 := stab_P5 2 (by norm_num) (by norm_num)
  have s25' : Stab (P25 10) := stab_P25 10 (by norm_num) (by norm_num)
  have sg : Stab (fun K => P5 2 K * (P5 2 K * (P5 2 K * P25 10 K))) := s2.mul (s2.mul (s2.mul s25'))
  have hg : PHs 0 = lim (fun K => P5 2 K * (P5 2 K * (P5 2 K * P25 10 K))) := by
    rw [lim_mul s2 (s2.mul (s2.mul s25')), lim_mul s2 (s2.mul s25'), lim_mul s2 s25', PHs]; ring
  rw [hg, ← coeff_shift_dil sg 8 40 (by norm_num) N (N + 1) (by omega)]
  congr 2
  rw [show (P5 2 (N + 1)) ^ 3 * expand ℤ 5 (P5 2 (N + 1))
      = P5 2 (N + 1) * (P5 2 (N + 1) * (P5 2 (N + 1) * P25 10 (N + 1))) by rw [expand5_P5_2]; ring]

lemma a0_3G : ∀ i, i < 4 → a0 3 false i = 3 := by decide

/-- **Signed 5-core counts of the identity `(3, G)` as coefficients of `X⁷²·(P_G/x)(X⁴⁰) = X³²·P_G(X⁴⁰)`**, with
`P_G/x = E(x⁵)³E(x²⁵)/(G(x)³G(x⁵))` the formal power series of `PGs_eq`. -/
theorem cores_series_3G (N : ℕ) :
    ∑ m ∈ coreSet N 3, wt (classes 3 false).1 (classes 3 false).2.1 (quad m)
      = (classes 3 false).2.2 * PowerSeries.coeff N (PowerSeries.X ^ 72 * dil 40 (PGs 3)) := by
  obtain ⟨b0, b1, b2, b3, e0, e1, e2, e3, h⟩ := cores_eq_prod_3G N
  have f0 : b0 = 3 := by have := a0_3G 0 (by norm_num); rw [e0] at this; exact_mod_cast this
  have f1 : b1 = 3 := by have := a0_3G 1 (by norm_num); rw [e1] at this; exact_mod_cast this
  have f2 : b2 = 3 := by have := a0_3G 2 (by norm_num); rw [e2] at this; exact_mod_cast this
  have f3 : b3 = 3 := by have := a0_3G 3 (by norm_num); rw [e3] at this; exact_mod_cast this
  subst f0 f1 f2 f3
  rw [prodJ_3G] at h
  simp only [Nat.cast_ofNat] at h
  rw [h]
  refine congrArg (fun t => (classes 3 false).2.2 * t) ?_
  have s1 := stab_P5 1 le_rfl (by norm_num)
  have s25' : Stab (P25 5) := stab_P25 5 (by norm_num) (by norm_num)
  have sg : Stab (fun K => P5 1 K * (P5 1 K * (P5 1 K * P25 5 K))) := s1.mul (s1.mul (s1.mul s25'))
  have hg : PGs 3 = lim (fun K => P5 1 K * (P5 1 K * (P5 1 K * P25 5 K))) := by
    rw [lim_mul s1 (s1.mul (s1.mul s25')), lim_mul s1 (s1.mul s25'), lim_mul s1 s25', PGs]; ring
  rw [hg, ← coeff_shift_dil sg 72 40 (by norm_num) N (N + 1) (by omega)]
  rw [show (P5 1 (N + 1)) ^ 3 * expand ℤ 5 (P5 1 (N + 1))
      = P5 1 (N + 1) * (P5 1 (N + 1) * (P5 1 (N + 1) * P25 5 (N + 1))) by rw [expand5_P5_1]; ring]

lemma aOf_range (b : ℕ) : 1 ≤ aOf b ∧ aOf b ≤ 4 := by unfold aOf; split_ifs <;> omega

lemma expand5_P5 (a n : ℕ) (ha : a ≤ 5) : expand ℤ 5 (P5 a n) = P25 (5 * a) n := by
  simp only [P5, P25, map_prod, map_mul, map_sub, map_one, map_pow, expand_X, ← pow_mul]
  refine prod_congr rfl fun k _ => ?_
  rw [show 5 * (a + 5 * k) = 5 * a + 25 * k by ring, show 5 * (5 - a + 5 * k) = 25 - 5 * a + 25 * k by omega,
    show 5 * (5 * (k + 1)) = 25 * (k + 1) by ring]

/-- **All eight identities**: the signed 5-core counts are `ε·[X^N] X^s·F(X⁴⁰)` with `s = b₀² + b₁² + b₂² + 5b₃²` and
`F = f(-x^{a₀},-x^{5-a₀}) f(-x^{a₁},-x^{5-a₁}) f(-x^{a₂},-x^{5-a₂}) f(-x^{5a₃},-x^{25-5a₃})`, `aᵢ = aOf bᵢ`, as formal power
series (each factor `E(x⁵)/G(x)`, `E(x⁵)/H(x)`, `E(x²⁵)/G(x⁵)` or `E(x²⁵)/H(x⁵)` by `P5s_mul_G`, `P5s_mul_H`, `P25s_eq`). -/
theorem cores_series (r : ℕ) (isH : Bool) (rels : List (V × ℤ)) (hc : certOK r isH rels = true) (N : ℕ) :
    ∃ b0 b1 b2 b3 : ℕ, a0 r isH 0 = b0 ∧ a0 r isH 1 = b1 ∧ a0 r isH 2 = b2 ∧ a0 r isH 3 = b3 ∧
      ∑ m ∈ coreSet N r, wt (classes r isH).1 (classes r isH).2.1 (quad m)
        = (classes r isH).2.2 * PowerSeries.coeff N (PowerSeries.X ^ (b0 * b0 + b1 * b1 + b2 * b2 + 5 * (b3 * b3))
          * dil 40 (lim (P5 (aOf b0)) * (lim (P5 (aOf b1)) * (lim (P5 (aOf b2)) * lim (P25 (5 * aOf b3)))))) := by
  obtain ⟨b0, b1, b2, b3, e0, e1, e2, e3, h⟩ := cores_eq_prod r isH rels hc N
  refine ⟨b0, b1, b2, b3, e0, e1, e2, e3, ?_⟩
  rw [h]
  refine congrArg (fun t => (classes r isH).2.2 * t) ?_
  have r0 := aOf_range b0
  have r1 := aOf_range b1
  have r2 := aOf_range b2
  have r3 := aOf_range b3
  have s0 := stab_P5 (aOf b0) r0.1 r0.2
  have s1 := stab_P5 (aOf b1) r1.1 r1.2
  have s2 := stab_P5 (aOf b2) r2.1 r2.2
  have s3 : Stab (P25 (5 * aOf b3)) := stab_P25 (5 * aOf b3) (by omega) (by omega)
  rw [← lim_mul s2 s3, ← lim_mul s1 (s2.mul s3), ← lim_mul s0 (s1.mul (s2.mul s3)),
    ← coeff_shift_dil (s0.mul (s1.mul (s2.mul s3))) _ 40 (by norm_num) N (N + 1) (by omega)]
  have hJ : J b0 1 (N + 1) * (J b1 1 (N + 1) * (J b2 1 (N + 1) * J b3 5 (N + 1)))
      = X ^ (b0 * b0 + b1 * b1 + b2 * b2 + 5 * (b3 * b3)) * expand ℤ 40 (P5 (aOf b0) (N + 1)
        * (P5 (aOf b1) (N + 1) * (P5 (aOf b2) (N + 1) * P25 (5 * aOf b3) (N + 1)))) := by
    rw [← expand5_P5 (aOf b3) _ (by omega)]
    simp only [J, map_mul, expand_expand]
    rw [show 40 * 1 = 40 from rfl, show 5 * 40 = 40 * 5 from rfl]
    ring
  rw [hJ]
theorem cores_series_0H' (N : ℕ) : type_of% (cores_series 0 true rels0H cert0H N) :=
  cores_series 0 true rels0H cert0H N
theorem cores_series_0G' (N : ℕ) : type_of% (cores_series 0 false rels0G cert0G N) :=
  cores_series 0 false rels0G cert0G N
theorem cores_series_1H' (N : ℕ) : type_of% (cores_series 1 true rels1H cert1H N) :=
  cores_series 1 true rels1H cert1H N
theorem cores_series_1G' (N : ℕ) : type_of% (cores_series 1 false rels1G cert1G N) :=
  cores_series 1 false rels1G cert1G N
theorem cores_series_2H' (N : ℕ) : type_of% (cores_series 2 true rels2H cert2H N) :=
  cores_series 2 true rels2H cert2H N
theorem cores_series_2G' (N : ℕ) : type_of% (cores_series 2 false rels2G cert2G N) :=
  cores_series 2 false rels2G cert2G N
theorem cores_series_3H' (N : ℕ) : type_of% (cores_series 3 true rels3H cert3H N) :=
  cores_series 3 true rels3H cert3H N
theorem cores_series_3G' (N : ℕ) : type_of% (cores_series 3 false rels3G cert3G N) :=
  cores_series 3 false rels3G cert3G N

/-- **All eight identities in the form of the article**: the signed 5-core counts are `ε·[X^N] X^{8(r+1)}·P_H(X⁴⁰)` for
`H` and `ε·[X^N] X^{8(r+1)+40}·(P_G/x)(X⁴⁰)` for `G`, with `P_H`, `P_G` the series of `PHs_eq`, `PGs_eq`. -/
theorem cores_series_PHG (r : ℕ) (hr : r ≤ 3) (isH : Bool) (rels : List (V × ℤ)) (hc : certOK r isH rels = true)
    (N : ℕ) :
    ∑ m ∈ coreSet N r, wt (classes r isH).1 (classes r isH).2.1 (quad m)
      = (classes r isH).2.2 * PowerSeries.coeff N (if isH then PowerSeries.X ^ (8 * (r + 1)) * dil 40 (PHs r)
          else PowerSeries.X ^ (8 * (r + 1) + 40) * dil 40 (PGs r)) := by
  obtain ⟨b0, b1, b2, b3, e0, e1, e2, e3, h⟩ := cores_series r isH rels hc N
  rw [h]
  refine congrArg (fun t => (classes r isH).2.2 * t) ?_
  have g0 : b0 = (a0 r isH 0).toNat := by rw [e0]; simp
  have g1 : b1 = (a0 r isH 1).toNat := by rw [e1]; simp
  have g2 : b2 = (a0 r isH 2).toNat := by rw [e2]; simp
  have g3 : b3 = (a0 r isH 3).toNat := by rw [e3]; simp
  subst g0 g1 g2 g3
  interval_cases r <;> cases isH <;> norm_num [a0, aOf, PHs, PGs] <;> ring_nf
theorem cores_series_PHG_0H (N : ℕ) : type_of% (cores_series_PHG 0 (by norm_num) true rels0H cert0H N) :=
  cores_series_PHG 0 (by norm_num) true rels0H cert0H N
theorem cores_series_PHG_0G (N : ℕ) : type_of% (cores_series_PHG 0 (by norm_num) false rels0G cert0G N) :=
  cores_series_PHG 0 (by norm_num) false rels0G cert0G N
theorem cores_series_PHG_1H (N : ℕ) : type_of% (cores_series_PHG 1 (by norm_num) true rels1H cert1H N) :=
  cores_series_PHG 1 (by norm_num) true rels1H cert1H N
theorem cores_series_PHG_1G (N : ℕ) : type_of% (cores_series_PHG 1 (by norm_num) false rels1G cert1G N) :=
  cores_series_PHG 1 (by norm_num) false rels1G cert1G N
theorem cores_series_PHG_2H (N : ℕ) : type_of% (cores_series_PHG 2 (by norm_num) true rels2H cert2H N) :=
  cores_series_PHG 2 (by norm_num) true rels2H cert2H N
theorem cores_series_PHG_2G (N : ℕ) : type_of% (cores_series_PHG 2 (by norm_num) false rels2G cert2G N) :=
  cores_series_PHG 2 (by norm_num) false rels2G cert2G N
theorem cores_series_PHG_3H (N : ℕ) : type_of% (cores_series_PHG 3 (by norm_num) true rels3H cert3H N) :=
  cores_series_PHG 3 (by norm_num) true rels3H cert3H N
theorem cores_series_PHG_3G (N : ℕ) : type_of% (cores_series_PHG 3 (by norm_num) false rels3G cert3G N) :=
  cores_series_PHG 3 (by norm_num) false rels3G cert3G N
end Pi
