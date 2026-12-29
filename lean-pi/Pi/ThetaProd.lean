import Pi.Theta
import Pi.Triple
/-!
# Theta coefficients of a product weight as coefficients of a product of four series
-/
namespace Pi
open Finset Polynomial

/-- `Σ_{|t| ≤ M} w(t) X^{k t²}`. -/
noncomputable def ser (w : ℤ → ℤ) (k M : ℕ) : ℤ[X] :=
  ∑ t ∈ Icc (-(M : ℤ)) M, C (w t) * X ^ (k * (t * t).toNat)

lemma ofTuple_injective : Function.Injective ofTuple := by
  intro s t h
  obtain ⟨a, b, c, d⟩ := s; obtain ⟨a', b', c', d'⟩ := t
  simp only [ofTuple, V.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl

lemma sphere_eq_box (N : ℕ) (M : ℕ) (hM : N ≤ M) :
    sphere (N : ℤ) = ((Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M).image
      ofTuple).filter (fun y => Q y = N) := by
  ext y
  rw [mem_sphere, mem_filter]
  constructor
  · intro h
    refine ⟨?_, h⟩
    have h' := h
    unfold Q at h'
    have ha := abs_le_of_sq_le (t := y.a) (N := N) (by nlinarith [mul_self_nonneg y.b, mul_self_nonneg y.c, mul_self_nonneg y.d])
    have hb := abs_le_of_sq_le (t := y.b) (N := N) (by nlinarith [mul_self_nonneg y.a, mul_self_nonneg y.c, mul_self_nonneg y.d])
    have hc := abs_le_of_sq_le (t := y.c) (N := N) (by nlinarith [mul_self_nonneg y.a, mul_self_nonneg y.b, mul_self_nonneg y.d])
    have hd := abs_le_of_sq_le (t := y.d) (N := N) (by nlinarith [mul_self_nonneg y.a, mul_self_nonneg y.b, mul_self_nonneg y.c])
    have hM' : (N : ℤ) ≤ M := by exact_mod_cast hM
    refine mem_image.2 ⟨(y.a, y.b, y.c, y.d), ?_, rfl⟩
    simp only [mem_product, mem_Icc]
    omega
  · exact fun h => h.2

theorem theta_prod (w1 w2 w3 w4 : ℤ → ℤ) (N M : ℕ) (hM : N ≤ M) :
    theta N (fun y => w1 y.a * w2 y.b * w3 y.c * w4 y.d)
      = (ser w1 1 M * (ser w2 1 M * (ser w3 1 M * ser w4 5 M))).coeff N := by
  set I := Icc (-(M : ℤ)) M
  -- theta side as a sum over the box
  have hθ : theta N (fun y => w1 y.a * w2 y.b * w3 y.c * w4 y.d)
      = ∑ t ∈ I ×ˢ I ×ˢ I ×ˢ I, if Q (ofTuple t) = N then
          w1 t.1 * w2 t.2.1 * w3 t.2.2.1 * w4 t.2.2.2 else 0 := by
    rw [theta, sphere_eq_box N M hM, sum_filter, sum_image (fun s _ t _ h => ofTuple_injective h)]
    rfl
  rw [hθ]
  simp only [ser, sum_mul, finsetSum_coeff, sum_product]
  simp only [mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun t1 _ => sum_congr rfl fun t2 _ => sum_congr rfl fun t3 _ =>
    sum_congr rfl fun t4 _ => ?_
  have hform : C (w1 t1) * X ^ (1 * (t1 * t1).toNat) * (C (w2 t2) * X ^ (1 * (t2 * t2).toNat)
      * (C (w3 t3) * X ^ (1 * (t3 * t3).toNat) * (C (w4 t4) * X ^ (5 * (t4 * t4).toNat))))
      = C (w1 t1 * w2 t2 * w3 t3 * w4 t4) * X ^ ((t1 * t1).toNat + (t2 * t2).toNat
          + (t3 * t3).toNat + 5 * (t4 * t4).toNat) := by
    simp only [map_mul, pow_add, one_mul]; ring
  rw [hform, coeff_C_mul, coeff_X_pow]
  have h1 := mul_self_nonneg t1; have h2 := mul_self_nonneg t2
  have h3 := mul_self_nonneg t3; have h4 := mul_self_nonneg t4
  have hQ : Q (ofTuple (t1, t2, t3, t4)) = N ↔ N = (t1 * t1).toNat + (t2 * t2).toNat
      + (t3 * t3).toNat + 5 * (t4 * t4).toNat := by
    simp only [Q, ofTuple]; omega
  simp only [hQ]
  split_ifs <;> simp
end Pi

namespace Pi
open Finset Polynomial

lemma eps1_neg (a0 : ℕ) (j : ℕ) :
    eps1 (((a0 : ℤ) - 10 * j) % 20) a0 = (-1) ^ j := by
  rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
  · rw [pow_mul]; simp only [eps1]; push_cast
    split_ifs <;> simp only [bne_iff_ne, ne_eq, beq_iff_eq] at * <;> first | omega | norm_num
  · rw [pow_succ, pow_mul]; simp only [eps1]; push_cast
    split_ifs <;> simp only [bne_iff_ne, ne_eq, beq_iff_eq] at * <;> first | omega | norm_num

lemma eps1_pos (a0 : ℕ) (i : ℕ) :
    eps1 (((a0 : ℤ) + 10 * (i + 1)) % 20) a0 = (-1) ^ (i + 1) := by
  rcases Nat.even_or_odd' (i + 1) with ⟨q, hq | hq⟩
  · rw [hq, pow_mul]; simp only [eps1]
    have : ((i : ℤ) + 1) = 2 * q := by exact_mod_cast hq
    rw [this]; split_ifs <;> simp only [bne_iff_ne, ne_eq, beq_iff_eq] at * <;> first | omega | norm_num
  · rw [hq, pow_succ, pow_mul]; simp only [eps1]
    have : ((i : ℤ) + 1) = 2 * q + 1 := by exact_mod_cast hq
    rw [this]; split_ifs <;> simp only [bne_iff_ne, ne_eq, beq_iff_eq] at * <;> first | omega | norm_num

lemma eps1_zero (a0 : ℕ) (t : ℤ) (h : ¬ (t - a0) % 10 = 0) : eps1 (t % 20) a0 = 0 := by
  simp only [eps1]; split_ifs <;> simp only [bne_iff_ne, ne_eq, beq_iff_eq] at * <;> first | rfl | omega


/-- The Jacobi product `∏_{k<n} (1 - x^{a+5k})(1 - x^{(5-a)+5k})(1 - x^{5(k+1)})`. -/
noncomputable def P5 (a n : ℕ) : ℤ[X] :=
  ∏ k ∈ range n, ((1 - X ^ (a + 5 * k)) * (1 - X ^ ((5 - a) + 5 * k)) * (1 - X ^ (5 * (k + 1))))

lemma cond_iff (k A u e d : ℕ) (hk : 0 < k) (hd : d = k * A + 40 * k * u) :
    d = k * (A + 40 * e) ↔ e = u := by
  rw [hd, mul_add, Nat.add_left_cancel_iff, show k * (40 * e) = 40 * k * e by ring]
  constructor
  · intro h; exact (Nat.eq_of_mul_eq_mul_left (by omega) h).symm
  · intro h; rw [h]

section
variable (a a0 : ℕ) (h5 : 2 * a + a0 = 5) (ha : 1 ≤ a)
include h5

lemma sq_neg_toNat (j : ℕ) :
    (((a0 : ℤ) - 10 * j) * ((a0 : ℤ) - 10 * j)).toNat = a0 * a0 + 40 * (a * j + 5 * Triple.tri j) := by
  have ht := Triple.two_tri j
  have hz : (2 * a + a0 : ℤ) = 5 := by exact_mod_cast h5
  have : ((a0 : ℤ) - 10 * j) * ((a0 : ℤ) - 10 * j) = ((a0 * a0 + 40 * (a * j + 5 * Triple.tri j) : ℕ) : ℤ) := by
    push_cast; linear_combination (-100 : ℤ) * ht + (-20 * (j : ℤ)) * hz
  rw [this, Int.toNat_natCast]

lemma sq_pos_toNat (i : ℕ) :
    (((a0 : ℤ) + 10 * (i + 1)) * ((a0 : ℤ) + 10 * (i + 1))).toNat
      = a0 * a0 + 40 * ((5 - a) * (i + 1) + 5 * Triple.tri (i + 1)) := by
  have ht := Triple.two_tri (i + 1)
  have hz : (2 * a + a0 : ℤ) = 5 := by exact_mod_cast h5
  have h5a : ((5 - a : ℕ) : ℤ) = 5 - a := by omega
  have : ((a0 : ℤ) + 10 * (i + 1)) * ((a0 : ℤ) + 10 * (i + 1))
      = ((a0 * a0 + 40 * ((5 - a) * (i + 1) + 5 * Triple.tri (i + 1)) : ℕ) : ℤ) := by
    push_cast; rw [h5a]; push_cast at ht; linear_combination (-100 : ℤ) * ht + (20 * ((i : ℤ) + 1)) * hz
  rw [this, Int.toNat_natCast]

lemma ser_coeff_split (k K d : ℕ) (hk : 1 ≤ k) (hd : d < K) :
    (ser (fun t => eps1 (t % 20) a0) k (10 * K + 10)).coeff d
      = ∑ j ∈ range (K + 1), (if d = k * (a0 * a0 + 40 * (a * j + 5 * Triple.tri j)) then (-1 : ℤ) ^ j else 0)
        + ∑ i ∈ range K, (if d = k * (a0 * a0 + 40 * ((5 - a) * (i + 1) + 5 * Triple.tri (i + 1)))
            then (-1 : ℤ) ^ (i + 1) else 0) := by
  set f : ℤ → ℤ := fun t => eps1 (t % 20) a0 * if d = k * (t * t).toNat then 1 else 0 with hf
  have hL : (ser (fun t => eps1 (t % 20) a0) k (10 * K + 10)).coeff d
      = ∑ t ∈ Icc (-((10 * K + 10 : ℕ) : ℤ)) (10 * K + 10 : ℕ), f t := by
    simp only [ser, finsetSum_coeff, coeff_C_mul, coeff_X_pow, hf]
  set g1 : ℕ → ℤ := fun j => (a0 : ℤ) - 10 * j
  set g2 : ℕ → ℤ := fun i => (a0 : ℤ) + 10 * (i + 1)
  have hinj1 : Set.InjOn g1 (range (K + 1) : Set ℕ) := fun x _ y _ h => by simp only [g1] at h; omega
  have hinj2 : Set.InjOn g2 (range K : Set ℕ) := fun x _ y _ h => by simp only [g2] at h; omega
  have hdisj : Disjoint ((range (K + 1)).image g1) ((range K).image g2) := by
    rw [disjoint_left]; intro t h1 h2
    obtain ⟨j, -, rfl⟩ := mem_image.1 h1; obtain ⟨i, -, hi⟩ := mem_image.1 h2
    simp only [g1, g2] at hi; omega
  have hsub : (range (K + 1)).image g1 ∪ (range K).image g2
      ⊆ Icc (-((10 * K + 10 : ℕ) : ℤ)) (10 * K + 10 : ℕ) := by
    intro t ht
    rcases mem_union.1 ht with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 h1; have := mem_range.1 hj
      simp only [g1, mem_Icc]; push_cast; omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h2; have := mem_range.1 hi
      simp only [g2, mem_Icc]; push_cast; omega
  have hzero : ∀ t ∈ Icc (-((10 * K + 10 : ℕ) : ℤ)) (10 * K + 10 : ℕ),
      t ∉ (range (K + 1)).image g1 ∪ (range K).image g2 → f t = 0 := by
    intro t _ hnot
    by_cases hm : (t - a0) % 10 = 0
    · -- t is far out, so k t² > d
      have hfar : t < (a0 : ℤ) - 10 * K ∨ (a0 : ℤ) + 10 * K < t := by
        by_contra hc
        push Not at hc
        apply hnot
        rcases le_or_gt t a0 with hle | hlt
        · refine mem_union_left _ (mem_image.2 ⟨((a0 - t) / 10).toNat, mem_range.2 (by omega), ?_⟩)
          simp only [g1]; omega
        · refine mem_union_right _ (mem_image.2 ⟨((t - a0) / 10 - 1).toNat, mem_range.2 (by omega), ?_⟩)
          simp only [g2]; omega
      have hbig : (K : ℤ) ≤ t * t := by
        have h5' : (a0 : ℤ) ≤ 5 := by omega
        rcases hfar with h | h <;> nlinarith
      have hne : d ≠ k * (t * t).toNat := by
        have : (K : ℤ) ≤ ((t * t).toNat : ℤ) := by rw [Int.toNat_of_nonneg (mul_self_nonneg t)]; exact hbig
        have : K ≤ (t * t).toNat := by exact_mod_cast this
        have : (t * t).toNat ≤ k * (t * t).toNat := Nat.le_mul_of_pos_left _ (by omega)
        omega
      simp only [hf, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    · simp only [hf, eps1_zero a0 t hm, zero_mul]
  rw [hL, ← sum_subset hsub hzero, sum_union hdisj, sum_image hinj1, sum_image hinj2]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    simp only [hf, g1, eps1_neg, sq_neg_toNat a a0 h5]
    split_ifs <;> simp
  · refine sum_congr rfl fun i _ => ?_
    simp only [hf, g2, sq_pos_toNat a a0 h5]
    rw [show ((a0 : ℤ) + 10 * ((i : ℤ) + 1)) = (a0 : ℤ) + 10 * (((i : ℕ) : ℤ) + 1) from rfl, eps1_pos]
    split_ifs <;> simp

lemma ser_mod (k K : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a) :
    X ^ K ∣ ser (fun t => eps1 (t % 20) a0) k (10 * K + 10)
      - X ^ (k * (a0 * a0)) * expand ℤ (40 * k) (P5 a K) := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, sub_eq_zero, ser_coeff_split a a0 h5 k K d hk hd, coeff_X_pow_mul',
    coeff_expand (by omega : 0 < 40 * k)]
  have ha2 : a ≤ 2 := by omega
  by_cases h1 : k * (a0 * a0) ≤ d
  · rw [if_pos h1]
    by_cases h2 : 40 * k ∣ d - k * (a0 * a0)
    · rw [if_pos h2]
      obtain ⟨u, hu⟩ := h2
      have hdu : d = k * (a0 * a0) + 40 * k * u := by omega
      have hm : (d - k * (a0 * a0)) / (40 * k) = u := by rw [hu]; exact Nat.mul_div_cancel_left u (by omega)
      have hn : 2 * u ≤ K := by
        have : 40 * u ≤ 40 * k * u := by nlinarith
        omega
      rw [hm, P5, Triple.jtp_coeff a (5 - a) 5 (by omega) ha (by omega) u K hn]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        simp only [cond_iff k (a0 * a0) u (a * j + 5 * Triple.tri j) d (by omega) hdu]
      · refine sum_congr rfl fun i _ => ?_
        simp only [cond_iff k (a0 * a0) u ((5 - a) * (i + 1) + 5 * Triple.tri (i + 1)) d (by omega) hdu]
    · rw [if_neg h2]
      have hz : ∀ e, ¬ d = k * (a0 * a0 + 40 * e) := by
        intro e he; apply h2; exact ⟨e, by rw [he]; rw [mul_add, Nat.add_sub_cancel_left]; ring⟩
      simp [hz]
  · rw [if_neg h1]
    have hz : ∀ e, ¬ d = k * (a0 * a0 + 40 * e) := by
      intro e he; apply h1; rw [he, mul_add]; exact Nat.le_add_right _ _
    simp [hz]
end

lemma dvd_mul_sub_mul {R : Type*} [CommRing R] {m s s' t t' : R} (h : m ∣ s - t) (h' : m ∣ s' - t') :
    m ∣ s * s' - t * t' := by
  have : s * s' - t * t' = s * (s' - t') + (s - t) * t' := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_left h _)

/-- `a` with `2a + a0 = 5`: `1` for `a0 = 3`, `2` for `a0 = 1`. -/
def aOf (a0 : ℕ) : ℕ := if a0 = 3 then 1 else 2

/-- The Jacobi factor of the one-dimensional theta series of `eps1 · a0` in `X^k t²`. -/
noncomputable def J (a0 k K : ℕ) : ℤ[X] := X ^ (k * (a0 * a0)) * expand ℤ (40 * k) (P5 (aOf a0) K)

lemma ser_mod' (a0 k K : ℕ) (ha0 : a0 = 1 ∨ a0 = 3) (hk : 1 ≤ k) :
    X ^ K ∣ ser (fun t => eps1 (t % 20) a0) k (10 * K + 10) - J a0 k K := by
  rcases ha0 with rfl | rfl
  · exact ser_mod 2 1 (by norm_num) k K hk (by norm_num)
  · exact ser_mod 1 3 (by norm_num) k K hk (by norm_num)

/-- **Theta series of a product of four `eps1` weights = product of four Jacobi products.** -/
theorem theta_eps4 (b0 b1 b2 b3 : ℕ) (h0 : b0 = 1 ∨ b0 = 3) (h1 : b1 = 1 ∨ b1 = 3)
    (h2 : b2 = 1 ∨ b2 = 3) (h3 : b3 = 1 ∨ b3 = 3) (N : ℕ) :
    theta N (fun y => eps1 (y.a % 20) b0 * eps1 (y.b % 20) b1 * eps1 (y.c % 20) b2 * eps1 (y.d % 20) b3)
      = (J b0 1 (N + 1) * (J b1 1 (N + 1) * (J b2 1 (N + 1) * J b3 5 (N + 1)))).coeff N := by
  rw [theta_prod (fun t => eps1 (t % 20) b0) (fun t => eps1 (t % 20) b1) (fun t => eps1 (t % 20) b2)
    (fun t => eps1 (t % 20) b3) N (10 * (N + 1) + 10) (by omega)]
  have hd := dvd_mul_sub_mul (ser_mod' b0 1 (N + 1) h0 le_rfl)
    (dvd_mul_sub_mul (ser_mod' b1 1 (N + 1) h1 le_rfl)
      (dvd_mul_sub_mul (ser_mod' b2 1 (N + 1) h2 le_rfl) (ser_mod' b3 5 (N + 1) h3 (by norm_num))))
  have := (X_pow_dvd_iff.mp hd) N (by omega)
  rw [coeff_sub, sub_eq_zero] at this
  exact this

lemma a0_cases (r : ℕ) (isH : Bool) (i : ℕ) : ∃ b : ℕ, (b = 1 ∨ b = 3) ∧ a0 r isH i = b := by
  unfold a0
  split_ifs
  · exact ⟨3, Or.inr rfl, rfl⟩
  · exact ⟨1, Or.inl rfl, rfl⟩
  · exact ⟨1, Or.inl rfl, rfl⟩
  · exact ⟨3, Or.inr rfl, rfl⟩

/-- **The product side of Theorem Π as a product of Jacobi products**: for each `r`, `isH` and `N`,
`θ_N(φ_R)` is the `N`-th coefficient of `∏ X^{k a0²} P(X^{40k})` over the four coordinates
(`k = 1, 1, 1, 5`), `P` the truncated triple product of `a = aOf a0`. -/
theorem theta_phiR_prod (r : ℕ) (isH : Bool) (N : ℕ) :
    ∃ b0 b1 b2 b3 : ℕ, a0 r isH 0 = b0 ∧ a0 r isH 1 = b1 ∧ a0 r isH 2 = b2 ∧ a0 r isH 3 = b3 ∧
      theta N (phiR r isH)
        = (J b0 1 (N + 1) * (J b1 1 (N + 1) * (J b2 1 (N + 1) * J b3 5 (N + 1)))).coeff N := by
  obtain ⟨b0, h0, e0⟩ := a0_cases r isH 0
  obtain ⟨b1, h1, e1⟩ := a0_cases r isH 1
  obtain ⟨b2, h2, e2⟩ := a0_cases r isH 2
  obtain ⟨b3, h3, e3⟩ := a0_cases r isH 3
  refine ⟨b0, b1, b2, b3, e0, e1, e2, e3, ?_⟩
  rw [← theta_eps4 b0 b1 b2 b3 h0 h1 h2 h3 N]
  congr 1
  funext y
  simp only [phiR, e0, e1, e2, e3]
end Pi
