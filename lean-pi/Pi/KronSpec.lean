import Pi.Kron2D
/-!
Kronecker's identity specialized to `x = q^{Mb}`, `y = q^{Ma}`, `Q = q^{M²}` (`1 ≤ a, b ≤ M - 1`), in `ℤ⟦X⟧`:
`f(x) f(y) Σ_{n,m} sgn q^{(a+Mn)(b+Mm)} = J · Σ_j (-1)^j q^{M² j(j-1)/2 + M(a+b) j + ab}` (`spec`), from `Kron.D_eq`.
Row 7, round 76 (17/12/2026).
-/
open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

namespace Kron

section LF
variable {ι κ : Type*}

/-- Locally finite family: for each `N`, outside a finite set every coefficient up to `N` vanishes. -/
def LF (F : ι → ℤ⟦X⟧) : Prop := ∀ N : ℕ, ∃ s : Finset ι, ∀ i ∉ s, ∀ p ≤ N, coeff p (F i) = 0

lemma LF.summable {F : ι → ℤ⟦X⟧} (hF : LF F) : Summable F :=
  summable_of_coeff fun N => by obtain ⟨s, hs⟩ := hF N; exact ⟨s, fun i hi => hs i hi N le_rfl⟩

lemma LF.mul {F : ι → ℤ⟦X⟧} {G : κ → ℤ⟦X⟧} (hF : LF F) (hG : LF G) : LF (fun x : ι × κ => F x.1 * G x.2) := by
  intro N
  obtain ⟨s, hs⟩ := hF N; obtain ⟨t, ht⟩ := hG N
  refine ⟨s ×ˢ t, fun x hx p hp => ?_⟩
  rw [mem_product, not_and_or] at hx
  rw [coeff_mul]
  refine sum_eq_zero fun ij hij => ?_
  have h := mem_antidiagonal.mp hij
  rcases hx with h1 | h1
  · rw [hs x.1 h1 ij.1 (by omega), zero_mul]
  · rw [ht x.2 h1 ij.2 (by omega), mul_zero]

lemma LF.comp_equiv {F : ι → ℤ⟦X⟧} (hF : LF F) (e : κ ≃ ι) : LF (F ∘ e) := by
  intro N
  obtain ⟨s, hs⟩ := hF N
  refine ⟨s.map e.symm.toEmbedding, fun i hi p hp => hs (e i) (fun h => hi ?_) p hp⟩
  rw [mem_map]; exact ⟨e i, h, by simp⟩

/-- A family of monomials `s_i X^{E_i}` whose exponents leave every bound outside a finite set. -/
lemma LF.of_mono {F : ι → ℤ⟦X⟧} (E : ι → ℕ) (c : ι → ℤ⟦X⟧) (hF : ∀ i, F i = X ^ E i * c i)
    (hE : ∀ N : ℕ, ∃ s : Finset ι, ∀ i ∉ s, N < E i ∨ c i = 0) : LF F := by
  intro N
  obtain ⟨s, hs⟩ := hE N
  refine ⟨s, fun i hi p hp => ?_⟩
  rcases hs i hi with h | h
  · rw [hF, coeff_X_pow_mul', if_neg (by omega)]
  · rw [hF, h, mul_zero, map_zero]

end LF

variable (M : ℕ)

/-- `θ(u) x^u` at `x = q^{Mt}`, `Q = q^{M²}`. -/
noncomputable def tw (t : ℕ) (u : ℤ) : ℤ⟦X⟧ := X ^ ((M : ℤ) ^ 2 * tz u + M * t * u).toNat * sg u

/-- `κ(n, m) x^n y^m q^{ab}` at `x = q^{Mb}`, `y = q^{Ma}`: the exponent is `(a + Mn)(b + Mm)`. -/
noncomputable def kz (a b : ℕ) (p : ℤ × ℤ) : ℤ⟦X⟧ :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 then X ^ (((a : ℤ) + M * p.1) * (b + M * p.2)).toNat
  else if p.1 < 0 ∧ p.2 < 0 then -X ^ (((a : ℤ) + M * p.1) * (b + M * p.2)).toNat else 0

/-- The coefficient of `(xy)^j` in `f(xy) q^{ab}`. -/
noncomputable def res (a b : ℕ) (j : ℤ) : ℤ⟦X⟧ :=
  X ^ ((M : ℤ) ^ 2 * tz j + M * (a + b) * j + a * b).toNat * sg j

variable {M}

lemma tw_exp_ge {t : ℕ} (ht : t + 1 ≤ M) (u : ℤ) : u * (u - 1) ≤ 2 * ((M : ℤ) ^ 2 * tz u + M * t * u) := by
  have h := two_tz u
  have hM : (t : ℤ) + 1 ≤ M := by exact_mod_cast ht
  have ht0 : (0 : ℤ) ≤ t := by positivity
  have hT : (0 : ℤ) ≤ tz u := by positivity
  have hM1 : (1 : ℤ) ≤ M := by omega
  have hM2 : (0 : ℤ) ≤ (M : ℤ) ^ 2 - 1 := by nlinarith
  rcases le_or_gt 0 u with hu | hu
  · have h1 := mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ M) ht0) hu
    have h2 := mul_nonneg hT hM2
    nlinarith
  · have hw : (0 : ℤ) ≤ (-u + 1) * ((M : ℤ) ^ 2 - 1) - 2 * M * t := by
      have h1 : (M : ℤ) * t ≤ (M : ℤ) ^ 2 - M := by nlinarith
      nlinarith
    have h3 := mul_nonneg (by omega : (0 : ℤ) ≤ -u) hw
    have e : 2 * ((M : ℤ) ^ 2 * tz u + M * t * u) - u * (u - 1) = (-u) * ((-u + 1) * ((M : ℤ) ^ 2 - 1) - 2 * M * t) := by
      linear_combination ((M : ℤ) ^ 2) * h
    nlinarith

lemma tw_LF {t : ℕ} (ht : t + 1 ≤ M) : LF (tw M t) := by
  refine LF.of_mono _ _ (fun u => rfl) fun N => ⟨Icc (-(N : ℤ) - 1) (N + 1), fun u hu => ?_⟩
  rw [mem_Icc] at hu
  have h := tw_exp_ge ht u
  have hb : (N : ℤ) + 2 ≤ |u| := by cases abs_cases u <;> omega
  have hsq : ((N : ℤ) + 2) * (N + 1) ≤ u * (u - 1) := by
    rcases abs_cases u with ⟨h1, _⟩ | ⟨h1, _⟩ <;> nlinarith
  have : (N : ℤ) < ((M : ℤ) ^ 2 * tz u + M * t * u) := by nlinarith
  left; omega

lemma kz_LF {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (haM : a + 1 ≤ M) (hbM : b + 1 ≤ M) : LF (kz M a b) := by
  refine LF.of_mono (fun p => (((a : ℤ) + M * p.1) * (b + M * p.2)).toNat)
    (fun p => if 0 ≤ p.1 ∧ 0 ≤ p.2 then 1 else if p.1 < 0 ∧ p.2 < 0 then -1 else 0)
    (fun p => by unfold kz; split_ifs <;> ring)
    fun N => ⟨Icc (-(N : ℤ) - 1) (N + 1) ×ˢ Icc (-(N : ℤ) - 1) (N + 1), fun p hp => ?_⟩
  rw [mem_product, mem_Icc, mem_Icc] at hp
  have hM : (1 : ℤ) ≤ M := by omega
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have haM' : (a : ℤ) + 1 ≤ M := by exact_mod_cast haM
  have hbM' : (b : ℤ) + 1 ≤ M := by exact_mod_cast hbM
  rcases le_or_gt 0 p.1 with h1 | h1 <;> rcases le_or_gt 0 p.2 with h2 | h2
  · -- both ≥ 0: (a + Mn)(b + Mm) ≥ max(n, m) + 1
    have e1 : p.1 + 1 ≤ (a : ℤ) + M * p.1 := by nlinarith
    have e2 : p.2 + 1 ≤ (b : ℤ) + M * p.2 := by nlinarith
    have : (N : ℤ) < ((a : ℤ) + M * p.1) * (b + M * p.2) := by
      by_cases hn : p.1 ≤ N + 1
      · have : (N : ℤ) + 1 < p.2 := by omega
        nlinarith
      · nlinarith
    left; omega
  · right; simp only [if_neg (show ¬ (0 ≤ p.1 ∧ 0 ≤ p.2) by omega), if_neg (show ¬ (p.1 < 0 ∧ p.2 < 0) by omega)]
  · right; simp only [if_neg (show ¬ (0 ≤ p.1 ∧ 0 ≤ p.2) by omega), if_neg (show ¬ (p.1 < 0 ∧ p.2 < 0) by omega)]
  · have e1 : -p.1 ≤ M * (-p.1) - a := by nlinarith
    have e2 : -p.2 ≤ M * (-p.2) - b := by nlinarith
    have : (N : ℤ) < ((a : ℤ) + M * p.1) * (b + M * p.2) := by
      have hpos1 : 1 ≤ M * (-p.1) - a := by nlinarith
      have hpos2 : 1 ≤ M * (-p.2) - b := by nlinarith
      have hprod : ((a : ℤ) + M * p.1) * (b + M * p.2) = (M * (-p.1) - a) * (M * (-p.2) - b) := by ring
      rw [hprod]
      by_cases hn : -p.1 ≤ N + 1
      · have : (N : ℤ) + 1 < -p.2 := by omega
        nlinarith
      · nlinarith
    left; omega

lemma LF.mul_left_any {ι : Type*} {F G : ι → ℤ⟦X⟧} (hG : LF G) : LF (fun i => F i * G i) := by
  intro N
  obtain ⟨s, hs⟩ := hG N
  refine ⟨s, fun i hi p hp => ?_⟩
  rw [coeff_mul]
  refine sum_eq_zero fun ij hij => ?_
  have h := mem_antidiagonal.mp hij
  rw [hs i hi ij.2 (by omega), mul_zero]

lemma tw_nonneg {t : ℕ} (ht : t + 1 ≤ M) (u : ℤ) : 0 ≤ (M : ℤ) ^ 2 * tz u + M * t * u := by
  have h := tw_exp_ge ht u
  have : 0 ≤ u * (u - 1) := by rw [← two_tz]; positivity
  linarith

lemma res_nonneg {a b : ℕ} (haM : a ≤ M) (hbM : b ≤ M) (j : ℤ) : 0 ≤ (M : ℤ) ^ 2 * tz j + M * (a + b) * j + a * b := by
  have h := two_tz j
  have hT : (0 : ℤ) ≤ tz j := by positivity
  have ha : (a : ℤ) ≤ M := by exact_mod_cast haM
  have hb : (b : ℤ) ≤ M := by exact_mod_cast hbM
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have hb0 : (0 : ℤ) ≤ b := by positivity
  have hM0 : (0 : ℤ) ≤ M := by positivity
  rcases le_or_gt 0 j with hj | hj
  · have := mul_nonneg (mul_nonneg hM0 (add_nonneg ha0 hb0)) hj
    have := mul_nonneg (sq_nonneg (M : ℤ)) hT
    have := mul_nonneg ha0 hb0
    linarith
  · have hab := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    rcases eq_or_lt_of_le (show j ≤ -1 by omega) with h1 | h1
    · subst h1; nlinarith
    · -- j ≤ -2: 2·value = 2(M-a)(M-b) + (w-1)(M²(w+2) - 2M(a+b)), w = -j
      have hw : (0 : ℤ) ≤ (M : ℤ) ^ 2 * (-j + 2) - 2 * M * (a + b) := by nlinarith
      have := mul_nonneg (by omega : (0 : ℤ) ≤ -j - 1) hw
      nlinarith

lemma res_LF {a b : ℕ} (haM : a ≤ M) (hbM : b ≤ M) (hM : 1 ≤ M) : LF (res M a b) := by
  refine LF.of_mono _ _ (fun j => rfl) fun N => ⟨Icc (-(N : ℤ) - 6) (N + 6), fun j hj => ?_⟩
  left
  rw [mem_Icc] at hj
  have h := two_tz j
  have ha : (a : ℤ) ≤ M := by exact_mod_cast haM
  have hb : (b : ℤ) ≤ M := by exact_mod_cast hbM
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have hb0 : (0 : ℤ) ≤ b := by positivity
  have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have hab := mul_nonneg ha0 hb0
  -- 2·value ≥ M² (j(j-1) - 4|j|) ≥ j(j-1) - 4|j| > 2N
  have key : (N : ℤ) < (M : ℤ) ^ 2 * tz j + M * (a + b) * j + a * b := by
    rcases le_or_gt 0 j with hj0 | hj0
    · have hbig : (N : ℤ) + 6 < j := by omega
      have h1 : (N : ℤ) < tz j := by nlinarith
      have := mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ M) (add_nonneg ha0 hb0)) hj0
      have hM2 : (1 : ℤ) ≤ (M : ℤ) ^ 2 := by nlinarith
      have h2 : (tz j : ℤ) ≤ (M : ℤ) ^ 2 * tz j := by
        have := mul_le_mul_of_nonneg_right hM2 (by positivity : (0 : ℤ) ≤ tz j); linarith
      linarith
    · have hbig : j < -(N : ℤ) - 6 := by omega
      have h1 : 0 ≤ (j : ℤ) * (j - 1) + 4 * j := by nlinarith
      have h3 : (0 : ℤ) ≤ (M : ℤ) ^ 2 * (j * (j - 1) + 4 * j) - (j * (j - 1) + 4 * j) := by
        have := mul_nonneg (by nlinarith : (0 : ℤ) ≤ (M : ℤ) ^ 2 - 1) h1; nlinarith
      have h4 : (M : ℤ) * (a + b) * j ≥ 2 * (M : ℤ) ^ 2 * j := by
        have h5 : (M : ℤ) * (a + b) ≤ 2 * (M : ℤ) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonpos_right h5 hj0.le; linarith
      nlinarith
  omega

variable (M)

/-- The `(j, l)` coefficient of the specialized product. -/
noncomputable def G (a b : ℕ) (j l : ℤ) : ℤ⟦X⟧ := ∑' p : ℤ × ℤ, tw M b (j - p.1) * tw M a (l - p.2) * kz M a b p

variable {M}

/-- Termwise: the specialized term is `x^j y^l q^{ab}` times the formal one. -/
lemma spec_term {a b : ℕ} (haM : a + 1 ≤ M) (hbM : b + 1 ≤ M) (j l : ℤ) (p : ℤ × ℤ) :
    X ^ (-((M : ℤ) * b * j + M * a * l + a * b)).toNat * (tw M b (j - p.1) * tw M a (l - p.2) * kz M a b p)
      = X ^ ((M : ℤ) * b * j + M * a * l + a * b).toNat * term (M ^ 2) j l p := by
  obtain ⟨n, m⟩ := p
  simp only
  set e : ℤ := (M : ℤ) * b * j + M * a * l + a * b with he
  have hee : (((e.toNat : ℕ) : ℤ) - ((-e).toNat : ℕ)) = e := by omega
  have h1 := tw_nonneg hbM (j - n)
  have h2 := tw_nonneg haM (l - m)
  have hE1 : ((((M : ℤ) ^ 2 * tz (j - n) + M * b * (j - n)).toNat : ℕ) : ℤ) = (M : ℤ) ^ 2 * tz (j - n) + M * b * (j - n) :=
    Int.toNat_of_nonneg h1
  have hE2 : ((((M : ℤ) ^ 2 * tz (l - m) + M * a * (l - m)).toNat : ℕ) : ℤ) = (M : ℤ) ^ 2 * tz (l - m) + M * a * (l - m) :=
    Int.toNat_of_nonneg h2
  unfold tw kz term θ κ
  simp only
  have ha' : (a : ℤ) + 1 ≤ M := by exact_mod_cast haM
  have hb' : (b : ℤ) + 1 ≤ M := by exact_mod_cast hbM
  by_cases hp : 0 ≤ n ∧ 0 ≤ m
  · have hE3 : (((((a : ℤ) + M * n) * (b + M * m)).toNat : ℕ) : ℤ) = ((a : ℤ) + M * n) * (b + M * m) :=
      Int.toNat_of_nonneg (mul_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) hp.1))
        (add_nonneg (by positivity) (mul_nonneg (by positivity) hp.2)))
    have hnm : (((n * m).toNat : ℕ) : ℤ) = n * m := Int.toNat_of_nonneg (by nlinarith)
    have hexp : (-e).toNat + (((M : ℤ) ^ 2 * tz (j - n) + M * b * (j - n)).toNat
        + (((M : ℤ) ^ 2 * tz (l - m) + M * a * (l - m)).toNat + ((((a : ℤ) + M * n) * (b + M * m)).toNat)))
        = e.toNat + (M ^ 2 * tz (j - n) + (M ^ 2 * tz (l - m) + M ^ 2 * (n * m).toNat)) := by
      zify; rw [hE1, hE2, hE3, hnm]; linear_combination -hee
    rw [if_pos hp, if_pos hp]
    have hX : (X : ℤ⟦X⟧) ^ (-e).toNat * (X ^ (((M : ℤ) ^ 2 * tz (j - n) + M * b * (j - n)).toNat)
        * (X ^ (((M : ℤ) ^ 2 * tz (l - m) + M * a * (l - m)).toNat) * X ^ ((((a : ℤ) + M * n) * (b + M * m)).toNat)))
        = X ^ e.toNat * (X ^ (M ^ 2 * tz (j - n)) * (X ^ (M ^ 2 * tz (l - m)) * X ^ (M ^ 2 * (n * m).toNat))) := by
      simp only [← pow_add]; rw [hexp]
    linear_combination (sg (j - n) * sg (l - m)) * hX
  · rw [if_neg hp, if_neg hp]
    by_cases hq : n < 0 ∧ m < 0
    · have hE3 : (((((a : ℤ) + M * n) * (b + M * m)).toNat : ℕ) : ℤ) = ((a : ℤ) + M * n) * (b + M * m) :=
        Int.toNat_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by nlinarith))
      have hnm : (((n * m).toNat : ℕ) : ℤ) = n * m := Int.toNat_of_nonneg (by nlinarith)
      have hexp : (-e).toNat + (((M : ℤ) ^ 2 * tz (j - n) + M * b * (j - n)).toNat
          + (((M : ℤ) ^ 2 * tz (l - m) + M * a * (l - m)).toNat + ((((a : ℤ) + M * n) * (b + M * m)).toNat)))
          = e.toNat + (M ^ 2 * tz (j - n) + (M ^ 2 * tz (l - m) + M ^ 2 * (n * m).toNat)) := by
        zify; rw [hE1, hE2, hE3, hnm]; linear_combination -hee
      rw [if_pos hq, if_pos hq]
      have hX : (X : ℤ⟦X⟧) ^ (-e).toNat * (X ^ (((M : ℤ) ^ 2 * tz (j - n) + M * b * (j - n)).toNat)
          * (X ^ (((M : ℤ) ^ 2 * tz (l - m) + M * a * (l - m)).toNat) * X ^ ((((a : ℤ) + M * n) * (b + M * m)).toNat)))
          = X ^ e.toNat * (X ^ (M ^ 2 * tz (j - n)) * (X ^ (M ^ 2 * tz (l - m)) * X ^ (M ^ 2 * (n * m).toNat))) := by
        simp only [← pow_add]; rw [hexp]
      linear_combination (-(sg (j - n) * sg (l - m))) * hX
    · rw [if_neg hq, if_neg hq]; ring

lemma G_summand_LF {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (haM : a + 1 ≤ M) (hbM : b + 1 ≤ M) (j l : ℤ) :
    LF (fun p : ℤ × ℤ => tw M b (j - p.1) * tw M a (l - p.2) * kz M a b p) :=
  LF.mul_left_any (F := fun p : ℤ × ℤ => tw M b (j - p.1) * tw M a (l - p.2)) (kz_LF ha hb haM hbM)

/-- `G j l = [j = l] · res j · J`. -/
theorem G_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (haM : a + 1 ≤ M) (hbM : b + 1 ≤ M) (j l : ℤ) :
    G M a b j l = if j = l then res M a b j * J (M ^ 2) else 0 := by
  have hM : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hrel : X ^ (-((M : ℤ) * b * j + M * a * l + a * b)).toNat * G M a b j l
      = X ^ ((M : ℤ) * b * j + M * a * l + a * b).toNat * D (M ^ 2) j l := by
    unfold G D
    rw [← ((G_summand_LF ha hb haM hbM j l).summable).tsum_mul_left, ← (term_summable hM j l).tsum_mul_left]
    exact tsum_congr fun p => spec_term haM hbM j l p
  rw [D_eq hM] at hrel
  split_ifs with h
  · subst h
    rw [if_pos rfl] at hrel
    apply Xpow_cancel (k := (-((M : ℤ) * b * j + M * a * j + a * b)).toNat)
    rw [hrel]
    have hr := res_nonneg (M := M) (a := a) (b := b) (by omega) (by omega) j
    set e : ℤ := (M : ℤ) * b * j + M * a * j + a * b with he
    have hee : (((e.toNat : ℕ) : ℤ) - ((-e).toNat : ℕ)) = e := by omega
    have hR : ((((M : ℤ) ^ 2 * tz j + M * (a + b) * j + a * b).toNat : ℕ) : ℤ) = (M : ℤ) ^ 2 * tz j + M * (a + b) * j + a * b :=
      Int.toNat_of_nonneg hr
    have hexp : e.toNat + M ^ 2 * tz j = (-e).toNat + ((M : ℤ) ^ 2 * tz j + M * (a + b) * j + a * b).toNat := by
      zify; rw [hR]; linear_combination hee
    unfold res θ
    have hX : (X : ℤ⟦X⟧) ^ e.toNat * X ^ (M ^ 2 * tz j) = X ^ (-e).toNat * X ^ ((M : ℤ) ^ 2 * tz j + M * (a + b) * j + a * b).toNat := by
      rw [← pow_add, ← pow_add, hexp]
    linear_combination (sg j * J (M ^ 2)) * hX
  · rw [if_neg h, mul_zero] at hrel
    apply Xpow_cancel (k := (-((M : ℤ) * b * j + M * a * l + a * b)).toNat)
    rw [hrel, mul_zero]

/-- **Kronecker's identity at `x = q^{Mb}`, `y = q^{Ma}`, `Q = q^{M²}`**:
`f(x) f(y) Σ_{n,m} sgn q^{(a+Mn)(b+Mm)} = J · Σ_j (-1)^j q^{M² j(j-1)/2 + M(a+b) j + ab}`. -/
theorem spec {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (haM : a + 1 ≤ M) (hbM : b + 1 ≤ M) :
    (∑' u, tw M b u) * (∑' v, tw M a v) * (∑' p, kz M a b p) = J (M ^ 2) * ∑' j, res M a b j := by
  have hA := tw_LF hbM
  have hB := tw_LF haM
  have hK := kz_LF ha hb haM hbM
  have hAB := LF.mul hA hB
  have hABK := LF.mul hAB hK
  rw [Summable.tsum_mul_tsum hA.summable hB.summable hAB.summable,
    Summable.tsum_mul_tsum hAB.summable hK.summable hABK.summable]
  let Ψ : (ℤ × ℤ) × (ℤ × ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
    { toFun := fun z => ((z.1.1 - z.2.1, z.1.2 - z.2.2), z.2)
      invFun := fun y => ((y.1.1 + y.2.1, y.1.2 + y.2.2), y.2)
      left_inv := fun z => by ext <;> simp
      right_inv := fun y => by ext <;> simp }
  have hS : Summable (fun z => tw M b (Ψ z).1.1 * tw M a (Ψ z).1.2 * kz M a b (Ψ z).2) :=
    (hABK.comp_equiv Ψ).summable
  rw [← Ψ.tsum_eq (fun z => tw M b z.1.1 * tw M a z.1.2 * kz M a b z.2), hS.tsum_prod]
  have hG : ∀ jl : ℤ × ℤ, ∑' nm : ℤ × ℤ, tw M b (Ψ (jl, nm)).1.1 * tw M a (Ψ (jl, nm)).1.2 * kz M a b (Ψ (jl, nm)).2
      = if jl.1 = jl.2 then res M a b jl.1 * J (M ^ 2) else 0 := fun jl => by
    rw [← G_eq ha hb haM hbM jl.1 jl.2]; rfl
  rw [tsum_congr hG]
  have hinj : Function.Injective (fun j : ℤ => (j, j)) := fun x y h => (Prod.mk.inj h).1
  rw [← hinj.tsum_eq (f := fun jl : ℤ × ℤ => if jl.1 = jl.2 then res M a b jl.1 * J (M ^ 2) else 0)
    (fun jl hjl => by
      by_contra h
      apply hjl
      have : jl.1 ≠ jl.2 := fun he => h ⟨jl.1, by ext <;> simp [he]⟩
      simp [this])]
  simp only [if_true]
  rw [Summable.tsum_mul_right _ (res_LF (by omega) (by omega) (by omega)).summable, mul_comm]

end Kron
