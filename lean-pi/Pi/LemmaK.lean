import Pi.KronSpec
import Pi.Jacobi
import Pi.DissectGH
/-!
Lemma K (`lem:Bdiss` of the article) in `ℤ⟦X⟧`: with `G = G(q⁵)`, `H = H(q⁵)`, `E = (q²⁵;q²⁵)_∞`,
`T₁ = Σ_{b=1}^{4} Σ_{n,m} sgn q^{(1+5n)(b+5m)}` and `T₂` the same with `a = 2`
(the sums `S(a,b) - S(5-a,5-b)` of the article),
`T₁ · H = E² (q G² + q² G H + q³ H²)` and `T₂ · G = E² (q² G² - q³ G H + q⁴ H²)`.
Row 7, round 76 (17/12/2026).
-/
open Finset
open scoped PowerSeries.WithPiTopology

namespace Kron
open Triple

lemma tz_natCast (j : ℕ) : tz (j : ℤ) = tri j := by
  have h1 := two_tz (j : ℤ); have h2 := two_tri j
  have : (tz (j : ℤ) : ℤ) = tri j := by linarith
  exact_mod_cast this

lemma tz_negSucc (i : ℕ) : (tz (-((i : ℤ) + 1)) : ℤ) = tri (i + 1) + (i + 1) := by
  have h1 := two_tz (-((i : ℤ) + 1)); have h2 := two_tri (i + 1)
  push_cast at h2
  linarith

lemma sg_natCast (j : ℕ) : sg (j : ℤ) = (-1) ^ j := by unfold sg; rw [Int.natAbs_natCast]

lemma sg_negSucc (i : ℕ) : sg (-((i : ℤ) + 1)) = (-1) ^ (i + 1) := by
  unfold sg; rw [Int.natAbs_neg, show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]

lemma coeff_tw (M t : ℕ) (u : ℤ) (N : ℕ) :
    PowerSeries.coeff N (tw M t u) = if ((M : ℤ) ^ 2 * tz u + M * t * u).toNat = N then (-1 : ℤ) ^ u.natAbs else 0 := by
  unfold tw sg
  rw [show ((-1 : PowerSeries ℤ)) ^ u.natAbs = PowerSeries.C ((-1 : ℤ) ^ u.natAbs) by simp, mul_comm,
    PowerSeries.coeff_C_mul_X_pow]
  split_ifs <;> first | rfl | omega

/-- **The theta series as a product**: `Σ_u (-1)^u q^{25 u(u-1)/2 + 5t u} = (q^{5t}, q^{25-5t}, q^{25}; q^{25})_∞`. -/
theorem theta_tsum {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 4) : ∑' u, tw 5 t u = lim (P25 (5 * t)) := by
  ext N
  rw [coeff_tsum (tw_LF (by omega)).summable]
  simp only [coeff_tw, Nat.cast_ofNat]
  set n := 2 * N with hn
  rw [coeff_lim (stab_P25 (5 * t) (by omega) (by omega)) (n := n) (by omega), P25,
    jtp_coeff (5 * t) (25 - 5 * t) 25 (by omega) (by omega) (by omega) N n le_rfl]
  have hpos : Set.InjOn (fun j : ℕ => (j : ℤ)) (range (n + 1) : Set ℕ) := fun x _ y _ h => by simpa using h
  have hneg : Set.InjOn (fun i : ℕ => -((i : ℤ) + 1)) (range n : Set ℕ) := fun x _ y _ h => by
    simp only at h; omega
  have hdisj : Disjoint ((range (n + 1)).image (fun j : ℕ => (j : ℤ))) ((range n).image (fun i : ℕ => -((i : ℤ) + 1))) := by
    rw [disjoint_left]; intro u h1 h2
    rw [mem_image] at h1 h2
    obtain ⟨j, -, rfl⟩ := h1; obtain ⟨i, -, h⟩ := h2; omega
  rw [tsum_eq_sum (s := (range (n + 1)).image (fun j : ℕ => (j : ℤ)) ∪ (range n).image (fun i : ℕ => -((i : ℤ) + 1))),
    sum_union hdisj, sum_image hpos, sum_image hneg]
  · congr 1
    · refine sum_congr rfl fun j _ => ?_
      have e : ((5 : ℤ) ^ 2 * tz (j : ℤ) + 5 * t * j).toNat = 5 * t * j + 25 * tri j := by
        rw [tz_natCast, show (5 : ℤ) ^ 2 * (tri j : ℕ) + 5 * t * j = ((5 * t * j + 25 * tri j : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast]
      simp only [e, Int.natAbs_natCast]
    · refine sum_congr rfl fun i _ => ?_
      have h1 := tz_negSucc i
      have e : ((5 : ℤ) ^ 2 * tz (-((i : ℤ) + 1)) + 5 * t * (-((i : ℤ) + 1))).toNat
          = (25 - 5 * t) * (i + 1) + 25 * tri (i + 1) := by
        have : (5 : ℤ) ^ 2 * tz (-((i : ℤ) + 1)) + 5 * t * (-((i : ℤ) + 1))
            = (((25 - 5 * t) * (i + 1) + 25 * tri (i + 1) : ℕ) : ℤ) := by
          rw [h1]; push_cast [show 5 * t ≤ 25 by omega]; ring
        rw [this, Int.toNat_natCast]
      simp only [e, show (-((i : ℤ) + 1)).natAbs = i + 1 by omega]
  · intro u hu
    rw [if_neg]
    intro he
    apply hu
    have h := tw_exp_ge (M := 5) (t := t) (by omega) u
    have hnn := tw_nonneg (M := 5) (t := t) (by omega) u
    have hle : (5 : ℤ) ^ 2 * tz u + 5 * t * u ≤ N := by
      rw [← he]; exact Int.self_le_toNat _
    rw [mem_union, mem_image, mem_image]
    rcases le_or_gt 0 u with h0 | h0
    · left
      refine ⟨u.toNat, mem_range.mpr ?_, by omega⟩
      by_contra hc
      have : (2 * N + 1 : ℤ) ≤ u := by omega
      simp only [Nat.cast_ofNat] at h; nlinarith
    · right
      refine ⟨(-u - 1).toNat, mem_range.mpr ?_, by omega⟩
      by_contra hc
      have : u ≤ -(2 * N + 1 : ℤ) := by omega
      simp only [Nat.cast_ofNat] at h; nlinarith

/-- `E = (q²⁵;q²⁵)_∞`, `g = 1/G(q⁵)`, `h = 1/H(q⁵)` in `ℤ⟦X⟧`. -/
noncomputable abbrev E : PowerSeries ℤ := lim (E25 (R := ℤ))
noncomputable abbrev g : PowerSeries ℤ := lim (RR5 (R := ℤ) 1)
noncomputable abbrev h : PowerSeries ℤ := lim (RR5 (R := ℤ) 2)

lemma RR5_four : (RR5 (R := ℤ) 4) = RR5 1 := by
  funext n; unfold RR5; refine prod_congr rfl fun k _ => ?_; ring_nf

lemma RR5_three : (RR5 (R := ℤ) 3) = RR5 2 := by
  funext n; unfold RR5; refine prod_congr rfl fun k _ => ?_; ring_nf

lemma Θ_eq {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 4) : ∑' u, tw 5 t u = lim (RR5 (R := ℤ) t) * E := by
  have hl : (P25s (5 * t) : PowerSeries ℤ) = lim (P25 (5 * t)) := by
    rw [P25s]; congr 1; funext n; exact Polynomial.map_id
  rw [theta_tsum ht ht', ← hl, P25s_eq t ht ht']

lemma Θ1 : ∑' u, tw 5 1 u = g * E := Θ_eq le_rfl (by norm_num)
lemma Θ2 : ∑' u, tw 5 2 u = h * E := Θ_eq (by norm_num) (by norm_num)
lemma Θ3 : ∑' u, tw 5 3 u = h * E := by rw [Θ_eq (by norm_num) (by norm_num), RR5_three]
lemma Θ4 : ∑' u, tw 5 4 u = g * E := by rw [Θ_eq (by norm_num) (by norm_num), RR5_four]

lemma J25 : J (5 ^ 2) = E ^ 3 := by
  have hE : Jac.Es 25 = E := by
    unfold Jac.Es E
    have : (fun n => Triple.qp (Polynomial.X ^ 25 : Polynomial ℤ) n) = E25 (R := ℤ) := by
      funext n; unfold Triple.qp E25; refine prod_congr rfl fun k _ => ?_; rw [← pow_mul]
    rw [this]
  rw [show (5 : ℕ) ^ 2 = 25 by norm_num, ← Jac.Es_cube (by norm_num), hE]

/-- `Σ_j res = q^{ab} Θ(a+b)` for `a + b ≤ 4`. -/
lemma res_low {a b : ℕ} (hab : a + b ≤ 4) : ∑' j, res 5 a b j = PowerSeries.X ^ (a * b) * ∑' u, tw 5 (a + b) u := by
  rw [← Summable.tsum_mul_left _ (tw_LF (M := 5) (t := a + b) (by omega)).summable]
  refine tsum_congr fun j => ?_
  have hnn := tw_nonneg (M := 5) (t := a + b) (by omega) j
  unfold res tw
  rw [← mul_assoc, ← pow_add]
  congr 2
  push_cast at hnn ⊢
  omega

/-- `Σ_j res = 0` for `a + b = 5` (`f(Q) = 0`). -/
lemma res_five {a b : ℕ} (hab : a + b = 5) : ∑' j, res 5 a b j = 0 := by
  have e : ∀ j : ℤ, res 5 a b j = -(PowerSeries.X ^ (a * b) * θ 25 (j + 1)) := fun j => by
    have h1 := tz_succ j
    have hnn : (0 : ℤ) ≤ 25 * tz (j + 1) := by positivity
    unfold res θ
    rw [sg_succ, show -(PowerSeries.X ^ (a * b) * (-sg j * PowerSeries.X ^ (25 * tz (j + 1))))
      = PowerSeries.X ^ (a * b + 25 * tz (j + 1)) * sg j by rw [pow_add]; ring]
    have : ((5 : ℕ) : ℤ) ^ 2 * tz j + (5 : ℕ) * ((a : ℤ) + b) * j + a * b = (a * b + 25 * tz (j + 1) : ℕ) := by
      have hab' : (a : ℤ) + b = 5 := by exact_mod_cast hab
      push_cast; rw [mul_assoc, hab', h1]; ring
    rw [this, Int.toNat_natCast]
  have hsum : Summable fun j : ℤ => θ 25 (j + 1) := (Equiv.addRight (1 : ℤ)).summable_iff.mpr (θ_summable (by norm_num))
  have h0 : ∑' j : ℤ, θ 25 (j + 1) = 0 := by
    rw [← tsum_θ (c := 25)]; exact (Equiv.addRight (1 : ℤ)).tsum_eq (θ 25)
  rw [tsum_congr e, tsum_neg, Summable.tsum_mul_left _ hsum, h0, mul_zero, neg_zero]

/-- `Σ_j res = -q^{(5-a)(5-b)} Θ(a+b-5)` for `a + b ≥ 6`. -/
lemma res_high {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hab : 6 ≤ a + b) :
    ∑' j, res 5 a b j = -(PowerSeries.X ^ ((5 - a) * (5 - b)) * ∑' u, tw 5 (a + b - 5) u) := by
  have hd := tw_LF (M := 5) (t := a + b - 5) (by omega)
  rw [← Summable.tsum_mul_left _ hd.summable, ← tsum_neg,
    ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun u => -(PowerSeries.X ^ ((5 - a) * (5 - b)) * tw 5 (a + b - 5) u))]
  refine tsum_congr fun j => ?_
  simp only [Equiv.coe_addRight]
  have h1 := tz_succ j
  have hnn := tw_nonneg (M := 5) (t := a + b - 5) (by omega) (j + 1)
  unfold res tw
  rw [sg_succ, show ∀ K : ℕ, -(PowerSeries.X ^ ((5 - a) * (5 - b)) * (PowerSeries.X ^ K * -sg j))
    = PowerSeries.X ^ ((5 - a) * (5 - b) + K) * sg j from fun K => by rw [pow_add]; ring]
  have hd5 : ((a + b - 5 : ℕ) : ℤ) = a + b - 5 := by omega
  have h55 : (((5 - a) * (5 - b) : ℕ) : ℤ) = (5 - a) * (5 - b) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have e : ((5 : ℕ) : ℤ) ^ 2 * tz j + (5 : ℕ) * ((a : ℤ) + b) * j + a * b
      = (((5 - a) * (5 - b) : ℕ) : ℤ) + ((((5 : ℕ) : ℤ) ^ 2 * tz (j + 1) + (5 : ℕ) * ((a + b - 5 : ℕ) : ℤ) * (j + 1))) := by
    rw [h55, hd5, h1]; push_cast; ring
  have e2 : ((((5 : ℕ) : ℤ) ^ 2 * tz j + (5 : ℕ) * ((a : ℤ) + b) * j + a * b)).toNat
      = (5 - a) * (5 - b) + ((((5 : ℕ) : ℤ) ^ 2 * tz (j + 1) + (5 : ℕ) * ((a + b - 5 : ℕ) : ℤ) * (j + 1))).toNat := by
    rw [e]; omega
  rw [e2]

/-- `S(a,b) - S(5-a,5-b) = Σ_{n,m} sgn q^{(a+5n)(b+5m)}`. -/
noncomputable abbrev Tk (a b : ℕ) : PowerSeries ℤ := ∑' p, kz 5 a b p

lemma E_ne : E ≠ 0 := by
  intro h0; have := congrArg (PowerSeries.coeff 0) h0
  rw [coeff_lim (stab_E25 (R := ℤ)) (n := 0) le_rfl] at this; simp [E25] at this
lemma g_ne : g ≠ 0 := by
  intro h0; have := congrArg (PowerSeries.coeff 0) h0
  rw [coeff_lim (stab_RR5 (R := ℤ) 1 (by norm_num) (by norm_num)) (n := 0) le_rfl] at this; simp [RR5] at this
lemma h_ne : h ≠ 0 := by
  intro h0; have := congrArg (PowerSeries.coeff 0) h0
  rw [coeff_lim (stab_RR5 (R := ℤ) 2 (by norm_num) (by norm_num)) (n := 0) le_rfl] at this; simp [RR5] at this

lemma gG : g * G5s = 1 := RR5_mul_G5s
lemma hH : h * H5s = 1 := RR5_mul_H5s

lemma spec5 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha4 : a ≤ 4) (hb4 : b ≤ 4) :
    (∑' u, tw 5 b u) * (∑' v, tw 5 a v) * Tk a b = E ^ 3 * ∑' j, res 5 a b j := by
  rw [← J25]; exact spec ha hb (by omega) (by omega)

lemma Tk11 : Tk 1 1 * H5s = E ^ 2 * (PowerSeries.X * G5s ^ 2) := by
  have hs := spec5 (a := 1) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Θ1, res_low (by norm_num), Θ2] at hs
  have hc : g ^ 2 * Tk 1 1 = E ^ 2 * (PowerSeries.X * h) :=
    mul_left_cancel₀ (pow_ne_zero 2 E_ne) (by linear_combination hs)
  linear_combination (G5s ^ 2 * H5s) * hc + (E ^ 2 * PowerSeries.X * G5s ^ 2) * hH
    - (Tk 1 1 * H5s * (g * G5s + 1)) * gG

lemma Tk12 : Tk 1 2 = E ^ 2 * (PowerSeries.X ^ 2 * G5s) := by
  have hs := spec5 (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Θ2, Θ1, res_low (by norm_num), Θ3] at hs
  have hc : g * Tk 1 2 = E ^ 2 * PowerSeries.X ^ 2 :=
    mul_left_cancel₀ (mul_ne_zero h_ne (pow_ne_zero 2 E_ne)) (by linear_combination hs)
  linear_combination G5s * hc - Tk 1 2 * gG

lemma Tk13 : Tk 1 3 = E ^ 2 * (PowerSeries.X ^ 3 * H5s) := by
  have hs := spec5 (a := 1) (b := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Θ3, Θ1, res_low (by norm_num), Θ4] at hs
  have hc : h * Tk 1 3 = E ^ 2 * PowerSeries.X ^ 3 :=
    mul_left_cancel₀ (mul_ne_zero g_ne (pow_ne_zero 2 E_ne)) (by linear_combination hs)
  linear_combination H5s * hc - Tk 1 3 * hH

lemma Tk14 : Tk 1 4 = 0 := by
  have hs := spec5 (a := 1) (b := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Θ4, Θ1, res_five (by norm_num), mul_zero] at hs
  have : (g * E) * (g * E) ≠ 0 := mul_ne_zero (mul_ne_zero g_ne E_ne) (mul_ne_zero g_ne E_ne)
  exact (mul_eq_zero.mp hs).resolve_left this

lemma Tk21 : Tk 2 1 = E ^ 2 * (PowerSeries.X ^ 2 * G5s) := by
  have hs := spec5 (a := 2) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Θ1, Θ2, res_low (by norm_num), Θ3] at hs
  have hc : g * Tk 2 1 = E ^ 2 * PowerSeries.X ^ 2 :=
    mul_left_cancel₀ (mul_ne_zero h_ne (pow_ne_zero 2 E_ne)) (by linear_combination hs)
  linear_combination G5s * hc - Tk 2 1 * gG

lemma Tk22 : Tk 2 2 * G5s = E ^ 2 * (PowerSeries.X ^ 4 * H5s ^ 2) := by
  have hs := spec5 (a := 2) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Θ2, res_low (by norm_num), Θ4] at hs
  have hc : h ^ 2 * Tk 2 2 = E ^ 2 * (PowerSeries.X ^ 4 * g) :=
    mul_left_cancel₀ (pow_ne_zero 2 E_ne) (by linear_combination hs)
  linear_combination (H5s ^ 2 * G5s) * hc + (E ^ 2 * PowerSeries.X ^ 4 * H5s ^ 2) * gG
    - (Tk 2 2 * G5s * (h * H5s + 1)) * hH

lemma Tk23 : Tk 2 3 = 0 := by
  have hs := spec5 (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Θ3, Θ2, res_five (by norm_num), mul_zero] at hs
  have : (h * E) * (h * E) ≠ 0 := mul_ne_zero (mul_ne_zero h_ne E_ne) (mul_ne_zero h_ne E_ne)
  exact (mul_eq_zero.mp hs).resolve_left this

lemma Tk24 : Tk 2 4 = -(E ^ 2 * (PowerSeries.X ^ 3 * H5s)) := by
  have hs := spec5 (a := 2) (b := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Θ4, Θ2, res_high (by norm_num) (by norm_num) (by norm_num), show 2 + 4 - 5 = 1 by norm_num, Θ1,
    show (5 - 2) * (5 - 4) = 3 by norm_num] at hs
  have hc : h * Tk 2 4 = -(E ^ 2 * PowerSeries.X ^ 3) :=
    mul_left_cancel₀ (mul_ne_zero g_ne (pow_ne_zero 2 E_ne)) (by linear_combination hs)
  linear_combination H5s * hc - Tk 2 4 * hH

/-- **Lemma K, ψ₁-part**: `T₁ H(q⁵) = E(q²⁵)² (q G² + q² G H + q³ H²)`, with `T₁ = Σ_{b=1}^4 (S(1,b) - S(4,5-b))`. -/
theorem lemmaK_T1 : (Tk 1 1 + Tk 1 2 + Tk 1 3 + Tk 1 4) * H5s
    = E ^ 2 * (PowerSeries.X * G5s ^ 2 + PowerSeries.X ^ 2 * G5s * H5s + PowerSeries.X ^ 3 * H5s ^ 2) := by
  rw [add_mul, add_mul, add_mul, Tk11, Tk12, Tk13, Tk14]; ring

/-- **Lemma K, ψ₂-part**: `T₂ G(q⁵) = E(q²⁵)² (q² G² - q³ G H + q⁴ H²)`, with `T₂ = Σ_{b=1}^4 (S(2,b) - S(3,5-b))`. -/
theorem lemmaK_T2 : (Tk 2 1 + Tk 2 2 + Tk 2 3 + Tk 2 4) * G5s
    = E ^ 2 * (PowerSeries.X ^ 2 * G5s ^ 2 - PowerSeries.X ^ 3 * G5s * H5s + PowerSeries.X ^ 4 * H5s ^ 2) := by
  rw [add_mul, add_mul, add_mul, Tk21, Tk22, Tk23, Tk24]; ring

end Kron
