import Mathlib

/-
Jacobi triple product at `q = X^c`, `z = X^a` (`a + b = c`, `a, b ≥ 1`), in `ℤ[X]`, coefficientwise.
Route: Cauchy's q-binomial theorem (`cauchy`), the finite triple product (`finite_jtp`, via Laurent
polynomials), and the limit `gauss (2n) M · (q;q)_n ≡ 1` (`gauss_qp_dvd`), giving `jtp_coeff`.
Written for row 7 (17/12/2026); no external formalization is used.
-/
open Finset

namespace Triple
variable {R : Type*} [CommRing R]

def gauss (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, m + 1 => gauss q n m + q ^ (m + 1) * gauss q n (m + 1)

def qp (q : R) (n : ℕ) : R := ∏ k ∈ range n, (1 - q ^ (k + 1))

def tri : ℕ → ℕ
  | 0 => 0
  | m + 1 => tri m + m

lemma gauss_zero_right (q : R) (n : ℕ) : gauss q n 0 = 1 := by cases n <;> rfl

lemma gauss_succ (q : R) (n m : ℕ) :
    gauss q (n + 1) (m + 1) = gauss q n m + q ^ (m + 1) * gauss q n (m + 1) := rfl

lemma gauss_eq_zero (q : R) : ∀ n m, n < m → gauss q n m = 0
  | 0, m + 1, _ => rfl
  | n + 1, m + 1, h => by
    rw [gauss_succ, gauss_eq_zero q n m (by omega), gauss_eq_zero q n (m + 1) (by omega)]; ring

lemma gauss_self (q : R) : ∀ n, gauss q n n = 1
  | 0 => rfl
  | n + 1 => by rw [gauss_succ, gauss_self q n, gauss_eq_zero q n (n + 1) (by omega)]; ring

lemma qp_succ (q : R) (n : ℕ) : qp q (n + 1) = qp q n * (1 - q ^ (n + 1)) := by
  simp [qp, prod_range_succ]

/-- `gauss q n m * (q;q)_m * (q;q)_{n-m} = (q;q)_n`. -/
lemma gauss_mul_qp (q : R) : ∀ n m, m ≤ n → gauss q n m * qp q m * qp q (n - m) = qp q n
  | n, 0, _ => by simp [gauss_zero_right, qp]
  | 0, m + 1, h => by omega
  | n + 1, m + 1, h => by
    rcases Nat.lt_or_ge m n with hmn | hmn
    · obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
      have h1 := gauss_mul_qp q (m + d + 1) m (by omega)
      have h2 := gauss_mul_qp q (m + d + 1) (m + 1) (by omega)
      rw [show m + d + 1 - m = d + 1 by omega] at h1
      rw [show m + d + 1 - (m + 1) = d by omega] at h2
      rw [show m + d + 1 + 1 - (m + 1) = d + 1 by omega, gauss_succ, qp_succ q m, qp_succ q d,
        qp_succ q (m + d + 1)]
      rw [qp_succ q m] at h2
      rw [qp_succ q d] at h1
      linear_combination (1 - q ^ (m + 1)) * h1 + q ^ (m + 1) * (1 - q ^ (d + 1)) * h2
    · have : m = n := by omega
      subst this
      simp [gauss_self, qp]

/-- Cauchy's q-binomial theorem. -/
theorem cauchy (q : R) : ∀ (N : ℕ) (t : R),
    ∏ k ∈ range N, (1 + t * q ^ k) = ∑ m ∈ range (N + 1), q ^ tri m * gauss q N m * t ^ m
  | 0, t => by simp [tri, gauss]
  | N + 1, t => by
    rw [prod_range_succ', show (fun k => 1 + t * q ^ (k + 1)) = fun k => 1 + (t * q) * q ^ k by
      funext k; ring, cauchy q N (t * q)]
    -- right side: split off m = 0
    rw [sum_range_succ' _ (N + 1)]
    simp only [gauss_succ, tri, gauss_zero_right, pow_zero, mul_one]
    have hz : gauss q N (N + 1) = 0 := gauss_eq_zero q N (N + 1) (by omega)
    -- left side: split the first sum at m = 0 as well
    have e1 : ∑ m ∈ range (N + 1), q ^ tri m * gauss q N m * (t * q) ^ m
        = 1 + ∑ m ∈ range N, q ^ tri (m + 1) * gauss q N (m + 1) * (t * q) ^ (m + 1) := by
      rw [sum_range_succ']; simp [tri, gauss_zero_right]; ring
    have e2 : ∑ m ∈ range (N + 1), q ^ (tri m + m) * (q ^ (m + 1) * gauss q N (m + 1)) * t ^ (m + 1)
        = ∑ m ∈ range N, q ^ tri (m + 1) * gauss q N (m + 1) * (t * q) ^ (m + 1) := by
      rw [sum_range_succ, hz]; simp only [mul_zero, zero_mul, add_zero]
      refine sum_congr rfl fun m _ => ?_
      simp only [tri]; ring
    have hS := e1.trans (congrArg (1 + ·) e2.symm)
    have hSt : (∑ m ∈ range (N + 1), q ^ tri m * gauss q N m * (t * q) ^ m) * t
        = ∑ m ∈ range (N + 1), q ^ (tri m + m) * gauss q N m * t ^ (m + 1) := by
      rw [sum_mul]; refine sum_congr rfl fun m _ => ?_; ring
    simp only [mul_add, add_mul, sum_add_distrib]
    linear_combination hS + hSt


lemma two_tri (k : ℕ) : (2 * (tri k : ℤ)) = k * (k - 1) := by
  induction k with
  | zero => simp [tri]
  | succ k ih => simp only [tri]; push_cast; linear_combination ih

lemma map_gauss {S : Type*} [CommRing S] (f : R →+* S) (q : R) :
    ∀ n m, f (gauss q n m) = gauss (f q) n m
  | 0, 0 => by simp [gauss]
  | 0, m + 1 => by simp [gauss]
  | n + 1, 0 => by simp [gauss]
  | n + 1, m + 1 => by simp [gauss_succ, map_gauss f q n m, map_gauss f q n (m + 1)]

open LaurentPolynomial

abbrev L := LaurentPolynomial ℤ

lemma toL_gauss (c n m : ℕ) :
    Polynomial.toLaurent (gauss (Polynomial.X ^ c : Polynomial ℤ) n m) = gauss (T (c : ℤ) : L) n m := by
  rw [map_gauss, Polynomial.toLaurent_X_pow]

section
variable (a b c : ℕ) (habc : a + b = c)
include habc

lemma left_part (n : ℕ) :
    (T ((b * n + c * tri n : ℕ) : ℤ) : L) * ∏ k ∈ range n, (1 - T ((a : ℤ) - c * ((k : ℤ) + 1)))
      = (-1) ^ n * ∏ k ∈ range n, (1 - T ((b + c * k : ℕ) : ℤ)) := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ]
    have hsplit : (T ((b * (n + 1) + c * tri (n + 1) : ℕ) : ℤ) : L)
        = T ((b * n + c * tri n : ℕ) : ℤ) * T ((b + c * n : ℕ) : ℤ) := by
      rw [← T_add]; congr 1; simp only [tri]; push_cast; ring
    have hkey : (T ((b + c * n : ℕ) : ℤ) : L) * (1 - T ((a : ℤ) - c * ((n : ℤ) + 1)))
        = -(1 - T ((b + c * n : ℕ) : ℤ)) := by
      rw [mul_sub, mul_one, ← T_add]
      have : ((b + c * n : ℕ) : ℤ) + ((a : ℤ) - c * ((n : ℤ) + 1)) = 0 := by
        rw [← habc]; push_cast; ring
      rw [this, T_zero]; ring
    rw [hsplit, pow_succ]
    have h2 := congrArg₂ (· * ·) ih hkey
    linear_combination h2

lemma exp_pos (n j : ℕ) :
    ((b * n + c * tri n : ℕ) : ℤ) + ((tri (n + j) : ℕ) : ℤ) * c + ((n + j : ℕ) : ℤ) * (a - c * n)
      = ((a * j + c * tri j : ℕ) : ℤ) := by
  have h1 := two_tri n; have h2 := two_tri (n + j); have h3 := two_tri j
  have hz : (a : ℤ) + b = c := by exact_mod_cast habc
  push_cast at *
  have : (2 : ℤ) * ((b * n + c * tri n) + tri (n + j) * c + (n + j) * (a - c * n))
      = 2 * (a * j + c * tri j) := by
    linear_combination c * h1 + c * h2 - c * h3 + 2 * n * hz
  exact mul_left_cancel₀ two_ne_zero this

lemma exp_neg (d i : ℕ) :
    ((b * (d + i + 1) + c * tri (d + i + 1) : ℕ) : ℤ) + ((tri d : ℕ) : ℤ) * c
      + ((d : ℕ) : ℤ) * (a - c * ((d + i + 1 : ℕ) : ℤ))
      = ((b * (i + 1) + c * tri (i + 1) : ℕ) : ℤ) := by
  have h1 := two_tri (d + i + 1); have h2 := two_tri d; have h3 := two_tri (i + 1)
  have hz : (a : ℤ) + b = c := by exact_mod_cast habc
  push_cast at *
  have : (2 : ℤ) * ((b * (d + i + 1) + c * tri (d + i + 1)) + tri d * c + d * (a - c * (d + i + 1)))
      = 2 * (b * (i + 1) + c * tri (i + 1)) := by
    linear_combination c * h1 + c * h2 - c * h3 + 2 * d * hz
  exact mul_left_cancel₀ two_ne_zero this

/-- The `m`-th term of Cauchy's identity at `q = T c`, `t = -T (a - c n)`. -/
noncomputable def F (n m : ℕ) : L :=
  (T (c : ℤ)) ^ tri m * gauss (T (c : ℤ)) (2 * n) m * (-T ((a : ℤ) - c * n)) ^ m

lemma termPos (n j : ℕ) :
    (T ((b * n + c * tri n : ℕ) : ℤ) : L) * F a c n (n + j)
      = (-1) ^ n * ((-1) ^ j * T ((a * j + c * tri j : ℕ) : ℤ) * gauss (T (c : ℤ)) (2 * n) (n + j)) := by
  unfold F
  rw [T_pow, neg_pow, T_pow]
  have h := exp_pos a b c habc n j
  calc _ = (-1) ^ (n + j) * (T ((b * n + c * tri n : ℕ) : ℤ) * T (((tri (n + j) : ℕ) : ℤ) * c)
        * T (((n + j : ℕ) : ℤ) * (a - c * n))) * gauss (T (c : ℤ) : L) (2 * n) (n + j) := by ring
    _ = _ := by rw [← T_add, ← T_add, h, pow_add]; ring

lemma termNeg (n i : ℕ) (hi : i < n) :
    (T ((b * n + c * tri n : ℕ) : ℤ) : L) * F a c n (n - 1 - i)
      = (-1) ^ n * ((-1) ^ (i + 1) * T ((b * (i + 1) + c * tri (i + 1) : ℕ) : ℤ)
          * gauss (T (c : ℤ)) (2 * n) (n - 1 - i)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + i + 1 := ⟨n - i - 1, by omega⟩
  rw [show d + i + 1 - 1 - i = d by omega]
  unfold F
  rw [T_pow, neg_pow, T_pow]
  have h := exp_neg a b c habc d i
  have hs : ((-1 : L)) ^ d = (-1) ^ (d + i + 1) * (-1) ^ (i + 1) := by
    rw [← pow_add, show d + i + 1 + (i + 1) = d + 2 * (i + 1) by ring, pow_add, pow_mul]; simp
  calc _ = (-1) ^ d * (T ((b * (d + i + 1) + c * tri (d + i + 1) : ℕ) : ℤ) * T (((tri d : ℕ) : ℤ) * c)
        * T (((d : ℕ) : ℤ) * (a - c * ((d + i + 1 : ℕ) : ℤ)))) * gauss (T (c : ℤ) : L) (2 * (d + i + 1)) d := by
          push_cast; ring
    _ = _ := by rw [← T_add, ← T_add, h, hs]; ring

open Polynomial in
/-- **Finite Jacobi triple product** at `q = X^c`, `z = X^a`, `a + b = c`. -/
theorem finite_jtp (n : ℕ) :
    ∏ k ∈ range n, ((1 - X ^ (a + c * k)) * (1 - X ^ (b + c * k)) : ℤ[X])
      = ∑ j ∈ range (n + 1), (-1) ^ j * X ^ (a * j + c * tri j) * gauss (X ^ c) (2 * n) (n + j)
        + ∑ i ∈ range n, (-1) ^ (i + 1) * X ^ (b * (i + 1) + c * tri (i + 1))
            * gauss (X ^ c) (2 * n) (n - 1 - i) := by
  have hC := cauchy (T (c : ℤ) : L) (2 * n) (-T ((a : ℤ) - c * n))
  have hC2 := congrArg (fun y => (T ((b * n + c * tri n : ℕ) : ℤ) : L) * y) hC
  -- left side
  have e1 : ∏ k ∈ range n, (1 + -T ((a : ℤ) - c * n) * T (c : ℤ) ^ k : L)
      = ∏ k ∈ range n, (1 - T ((a : ℤ) - c * ((k : ℤ) + 1))) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    rw [T_pow, neg_mul, ← T_add, ← sub_eq_add_neg]
    congr 2
    have hcast : ((n - 1 - k : ℕ) : ℤ) = n - 1 - k := by omega
    rw [hcast]; ring
  have e2 : ∏ k ∈ range n, (1 + -T ((a : ℤ) - c * n) * T (c : ℤ) ^ (n + k) : L)
      = ∏ k ∈ range n, (1 - T ((a + c * k : ℕ) : ℤ)) := by
    refine prod_congr rfl fun k _ => ?_
    rw [T_pow, neg_mul, ← T_add, ← sub_eq_add_neg]
    congr 2; push_cast; ring
  rw [two_mul, prod_range_add, e1, e2, ← mul_assoc, left_part a b c habc n] at hC2
  -- right side
  rw [show n + n + 1 = n + (n + 1) by ring, sum_range_add, mul_add, mul_sum, mul_sum,
    ← sum_range_reflect] at hC2
  have hneg : ∀ i ∈ range n, (T ((b * n + c * tri n : ℕ) : ℤ) : L)
      * ((T (c : ℤ)) ^ tri (n - 1 - i) * gauss (T (c : ℤ)) (n + n) (n - 1 - i)
        * (-T ((a : ℤ) - c * n)) ^ (n - 1 - i))
      = (-1) ^ n * ((-1) ^ (i + 1) * T ((b * (i + 1) + c * tri (i + 1) : ℕ) : ℤ)
          * gauss (T (c : ℤ)) (2 * n) (n - 1 - i)) := fun i hi => by
    rw [← two_mul]; exact termNeg a b c habc n i (mem_range.mp hi)
  have hpos : ∀ j ∈ range (n + 1), (T ((b * n + c * tri n : ℕ) : ℤ) : L)
      * ((T (c : ℤ)) ^ tri (n + j) * gauss (T (c : ℤ)) (n + n) (n + j)
        * (-T ((a : ℤ) - c * n)) ^ (n + j))
      = (-1) ^ n * ((-1) ^ j * T ((a * j + c * tri j : ℕ) : ℤ) * gauss (T (c : ℤ)) (2 * n) (n + j)) :=
    fun j _ => by rw [← two_mul]; exact termPos a b c habc n j
  rw [sum_congr rfl hneg, sum_congr rfl hpos, ← mul_sum, ← mul_sum, ← mul_add] at hC2
  apply Polynomial.toLaurent_injective
  have hs : ((-1 : L)) ^ n * (-1) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  simp only [map_prod, map_mul, map_sub, map_one, map_add, map_sum, map_pow, map_neg,
    Polynomial.toLaurent_X, T_pow, mul_one, toL_gauss]
  rw [prod_mul_distrib]
  have := congrArg (fun y => ((-1 : L)) ^ n * y) hC2
  simp only [← mul_assoc, hs, one_mul] at this
  linear_combination this
end

section limit
open Polynomial

lemma tail_dvd (q : R) (s : ℕ) : ∀ t, q ^ (s + 1) ∣ ∏ k ∈ range t, (1 - q ^ (s + 1 + k)) - 1
  | 0 => by simp
  | t + 1 => by
    rw [prod_range_succ]
    obtain ⟨r, hr⟩ := tail_dvd q s t
    refine ⟨r - (∏ k ∈ range t, (1 - q ^ (s + 1 + k))) * q ^ t, ?_⟩
    have : ∏ k ∈ range t, (1 - q ^ (s + 1 + k)) = 1 + q ^ (s + 1) * r := by linear_combination hr
    rw [this]; ring

lemma qp_add (q : R) (s t : ℕ) :
    qp q (s + t) = qp q s * ∏ k ∈ range t, (1 - q ^ (s + 1 + k)) := by
  unfold qp; rw [prod_range_add]; congr 1; refine prod_congr rfl fun k _ => ?_; ring_nf

lemma qp_sub_dvd (q : R) {s n : ℕ} (h : s ≤ n) : q ^ (s + 1) ∣ qp q n - qp q s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [qp_add]
  obtain ⟨r, hr⟩ := tail_dvd q s t
  exact ⟨qp q s * r, by linear_combination qp q s * hr⟩

lemma qp_ne_zero {c : ℕ} (hc : 1 ≤ c) (n : ℕ) : qp (X ^ c : ℤ[X]) n ≠ 0 := by
  unfold qp
  rw [prod_ne_zero_iff]
  intro k _ h
  have h2 := congrArg (fun p : ℤ[X] => p.coeff 0) h
  simp only [coeff_sub, Polynomial.coeff_one, coeff_zero, ← pow_mul, coeff_X_pow] at h2
  have : 0 < c * (k + 1) := Nat.mul_pos (by omega) (by omega)
  split_ifs at h2 <;> simp_all

/-- `gauss (2n) M * (q;q)_n ≡ 1 (mod q^{M'+1})`, `M' = min M (2n - M)`. -/
lemma gauss_qp_dvd {c : ℕ} (hc : 1 ≤ c) (n M' M : ℕ) (hM : M' ≤ n)
    (hsym : gauss (X ^ c : ℤ[X]) (2 * n) M * qp (X ^ c) M' * qp (X ^ c) (2 * n - M')
      = qp (X ^ c) (2 * n)) :
    (X ^ c : ℤ[X]) ^ (M' + 1) ∣ gauss (X ^ c) (2 * n) M * qp (X ^ c) n - 1 := by
  set q : ℤ[X] := X ^ c
  set g := gauss q (2 * n) M
  have hsplit : qp q (2 * n) = qp q (2 * n - M') * ∏ k ∈ range M', (1 - q ^ (2 * n - M' + 1 + k)) := by
    rw [← qp_add]; congr 1; omega
  have hgq : g * qp q M' = ∏ k ∈ range M', (1 - q ^ (2 * n - M' + 1 + k)) := by
    apply mul_left_cancel₀ (qp_ne_zero hc (2 * n - M'))
    rw [← hsplit, ← hsym]; ring
  obtain ⟨r1, hr1⟩ := tail_dvd q (2 * n - M') M'
  obtain ⟨r2, hr2⟩ := qp_sub_dvd q hM
  have hle : M' + 1 ≤ 2 * n - M' + 1 := by omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨g * r2 + q ^ t * r1, ?_⟩
  rw [← hgq] at hr1
  rw [ht, pow_add] at hr1
  linear_combination g * hr2 + hr1

lemma coeff_X_pow_mul_near_one (e K N : ℕ) (h : ℤ[X]) (hK : X ^ K ∣ h - 1) (hN : N < e + K) :
    (X ^ e * h).coeff N = if e = N then 1 else 0 := by
  have hd : X ^ (e + K) ∣ X ^ e * (h - 1) := by rw [pow_add]; exact mul_dvd_mul_left _ hK
  have h0 := (X_pow_dvd_iff.mp hd) N hN
  have : X ^ e * h = X ^ e + X ^ e * (h - 1) := by ring
  rw [this, coeff_add, h0, add_zero, coeff_X_pow]
  split_ifs <;> omega

lemma term_coeff (e K N : ℕ) (s : ℤ) (h : ℤ[X]) (hK : X ^ K ∣ h - 1) (hfar : e ≤ N → N < e + K) :
    (Polynomial.C s * (X ^ e * h)).coeff N = if e = N then s else 0 := by
  rw [coeff_C_mul]
  by_cases he : e ≤ N
  · rw [coeff_X_pow_mul_near_one e K N h hK (hfar he)]; split_ifs <;> simp
  · rw [coeff_X_pow_mul']; split_ifs <;> omega

variable (a b c : ℕ) (habc : a + b = c)
include habc

/-- **Jacobi triple product**, coefficientwise, at `q = X^c`, `z = X^a`, `a + b = c`, `a, b ≥ 1`:
for `n ≥ 2N` the coefficient of `X^N` in `∏_{k<n} (1 - X^{a+ck})(1 - X^{b+ck})(1 - X^{c(k+1)})`
is `∑_{j ∈ ℤ, e(j) = N} (-1)^j`, with `e(j) = a j + c j(j-1)/2`
(`j ≥ 0`: `a j + c·tri j`; `j = -(i+1)`: `b (i+1) + c·tri (i+1)`). -/
theorem jtp_coeff (ha : 1 ≤ a) (hb : 1 ≤ b) (N n : ℕ) (hn : 2 * N ≤ n) :
    (∏ k ∈ range n, ((1 - X ^ (a + c * k)) * (1 - X ^ (b + c * k)) * (1 - X ^ (c * (k + 1)))
      : ℤ[X])).coeff N
      = ∑ j ∈ range (n + 1), (if a * j + c * tri j = N then (-1 : ℤ) ^ j else 0)
        + ∑ i ∈ range n, (if b * (i + 1) + c * tri (i + 1) = N then (-1 : ℤ) ^ (i + 1) else 0) := by
  have hc : 1 ≤ c := by omega
  have hq : ∏ k ∈ range n, (1 - X ^ (c * (k + 1)) : ℤ[X]) = qp (X ^ c) n := by
    unfold qp; refine prod_congr rfl fun k _ => ?_; rw [← pow_mul]
  rw [prod_mul_distrib, hq, finite_jtp a b c habc n, add_mul, sum_mul, sum_mul, coeff_add,
    Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    have hform : (-1 : ℤ[X]) ^ j * X ^ (a * j + c * tri j) * gauss (X ^ c) (2 * n) (n + j) * qp (X ^ c) n
        = Polynomial.C ((-1 : ℤ) ^ j) * (X ^ (a * j + c * tri j) * (gauss (X ^ c) (2 * n) (n + j) * qp (X ^ c) n)) := by
      rw [map_pow, map_neg, map_one]; ring
    rw [hform]
    by_cases hjN : j ≤ N
    · have hsym : gauss (X ^ c : ℤ[X]) (2 * n) (n + j) * qp (X ^ c) (n - j) * qp (X ^ c) (2 * n - (n - j))
          = qp (X ^ c) (2 * n) := by
        have := gauss_mul_qp (X ^ c : ℤ[X]) (2 * n) (n + j) (by omega)
        rw [show 2 * n - (n + j) = n - j by omega] at this
        rw [show 2 * n - (n - j) = n + j by omega, ← this]; ring
      have hd := gauss_qp_dvd hc n (n - j) (n + j) (by omega) hsym
      rw [← pow_mul] at hd
      apply term_coeff _ _ _ _ _ hd
      intro _
      have : n - j + 1 ≤ c * (n - j + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · apply term_coeff _ 0 _ _ _ (by simp)
      intro he
      exfalso
      have : j ≤ a * j := Nat.le_mul_of_pos_left _ (by omega)
      have : a * j ≤ a * j + c * tri j := Nat.le_add_right _ _
      omega
  · refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    have hform : (-1 : ℤ[X]) ^ (i + 1) * X ^ (b * (i + 1) + c * tri (i + 1))
          * gauss (X ^ c) (2 * n) (n - 1 - i) * qp (X ^ c) n
        = Polynomial.C ((-1 : ℤ) ^ (i + 1)) * (X ^ (b * (i + 1) + c * tri (i + 1))
          * (gauss (X ^ c) (2 * n) (n - 1 - i) * qp (X ^ c) n)) := by
      rw [map_pow, map_neg, map_one]; ring
    rw [hform]
    by_cases hiN : i + 1 ≤ N
    · have hsym := gauss_mul_qp (X ^ c : ℤ[X]) (2 * n) (n - 1 - i) (by omega)
      have hd := gauss_qp_dvd hc n (n - 1 - i) (n - 1 - i) (by omega) hsym
      rw [← pow_mul] at hd
      apply term_coeff _ _ _ _ _ hd
      intro _
      have : n - 1 - i + 1 ≤ c * (n - 1 - i + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · apply term_coeff _ 0 _ _ _ (by simp)
      intro he
      exfalso
      have : i + 1 ≤ b * (i + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have : b * (i + 1) ≤ b * (i + 1) + c * tri (i + 1) := Nat.le_add_right _ _
      omega

end limit
end Triple
