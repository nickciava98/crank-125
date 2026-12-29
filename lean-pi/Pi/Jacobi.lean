import Pi.Triple
import Pi.DissectSeries
import Pi.Kron2D
/-!
Jacobi's identity `(q;q)_∞^3 = Σ_{j ∈ ℤ} (-j) (-1)^j q^{j(j-1)/2}` at `q = X^c`, in `ℤ⟦X⟧`.
Route: Cauchy's q-binomial theorem in `L[z]` at `t = -q^{-n} z`, derivative at `z = 1` (finite form `fin_jacobi`),
then the limit `n → ∞` with `gauss (2n) m · (q;q)_n ≡ 1`.
Row 7, round 76 (17/12/2026).
-/
open Finset
open scoped PowerSeries.WithPiTopology

namespace Jac
open Triple LaurentPolynomial

section finite
open Polynomial

variable (c n : ℕ)

/-- The coefficient `d m` of `z^m` in Cauchy's sum at `q = T c`, `t = -T(-cn) z`. -/
noncomputable def dm (m : ℕ) : L :=
  T (((tri m : ℕ) : ℤ) * c) * gauss (T (c : ℤ)) (2 * n) m * (-T (-((c : ℤ) * n))) ^ m

lemma cauchy_z : (∏ k ∈ range (2 * n), (1 - Polynomial.C (T ((c : ℤ) * k - c * n)) * X) : L[X])
    = ∑ m ∈ range (2 * n + 1), Polynomial.C (dm c n m) * X ^ m := by
  have hC := cauchy (Polynomial.C (T (c : ℤ) : L)) (2 * n) (-(Polynomial.C (T (-((c : ℤ) * n)) : L)) * X)
  have e1 : ∀ k : ℕ, (1 + -(Polynomial.C (T (-((c : ℤ) * n)) : L)) * X * Polynomial.C (T (c : ℤ) : L) ^ k : L[X])
      = 1 - Polynomial.C (T ((c : ℤ) * k - c * n)) * X := fun k => by
    rw [← map_pow, T_pow]
    calc (1 + -(Polynomial.C (T (-((c : ℤ) * n)) : L)) * X * Polynomial.C (T ((k : ℤ) * c) : L) : L[X])
        = 1 - Polynomial.C (T (-((c : ℤ) * n)) * T ((k : ℤ) * c)) * X := by rw [map_mul]; ring
      _ = _ := by rw [← T_add]; congr 3; ring_nf
  simp only [e1] at hC
  rw [hC]
  refine sum_congr rfl fun m _ => ?_
  unfold dm
  rw [← map_gauss Polynomial.C, ← map_pow, T_pow, mul_pow, ← map_neg, ← map_pow, map_mul, map_mul]
  ring

/-- The factor `(1 - z)` at `k = n`. -/
lemma prod_split (hn : 1 ≤ n) : (∏ k ∈ range (2 * n), (1 - Polynomial.C (T ((c : ℤ) * k - c * n)) * X) : L[X])
    = (∏ k ∈ range n, (1 - Polynomial.C (T ((c : ℤ) * k - c * n)) * X))
      * ((∏ k ∈ range (n - 1), (1 - Polynomial.C (T ((c : ℤ) * (k + 1))) * X)) * (1 - X)) := by
  rw [two_mul, prod_range_add]
  congr 1
  have hfac : ∀ x : ℕ, (1 - Polynomial.C (T ((c : ℤ) * ((n + x : ℕ) : ℤ) - c * n)) * X : L[X])
      = 1 - Polynomial.C (T ((c : ℤ) * x)) * X := fun x => by
    rw [show (c : ℤ) * ((n + x : ℕ) : ℤ) - c * n = c * x by push_cast; ring]
  rw [prod_congr rfl fun x _ => hfac x]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [prod_range_succ', show n' + 1 - 1 = n' by omega]
  have h0 : (1 - Polynomial.C (T ((c : ℤ) * ((0 : ℕ) : ℤ))) * X : L[X]) = 1 - X := by
    rw [Nat.cast_zero, mul_zero, T_zero, map_one, one_mul]
  rw [h0]
  congr 1

lemma eval_deriv_split (A B : L[X]) : ((derivative (A * (B * (1 - X)))).eval 1) = -(A.eval 1 * B.eval 1) := by
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X, eval_add, eval_mul, eval_sub, eval_one,
    eval_X, eval_zero]
  ring

/-- `Σ_m d_m · m = -(A(1) B(1))` and `Σ_m d_m = 0`. -/
lemma deriv_identity (hn : 1 ≤ n) :
    ∑ m ∈ range (2 * n + 1), dm c n m * (m : L)
      = -((∏ k ∈ range n, (1 - T ((c : ℤ) * k - c * n))) * ∏ k ∈ range (n - 1), (1 - T ((c : ℤ) * (k + 1)))) := by
  have h := congrArg (fun p => (derivative p).eval 1) ((prod_split c n hn).symm.trans (cauchy_z c n))
  rw [eval_deriv_split] at h
  rw [derivative_sum, eval_finsetSum] at h
  simp only [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_one, one_pow, mul_one, eval_prod, eval_sub,
    eval_X] at h
  rw [← h]

lemma sum_dm (hn : 1 ≤ n) : ∑ m ∈ range (2 * n + 1), dm c n m = 0 := by
  have h := congrArg (fun p => p.eval 1) ((prod_split c n hn).symm.trans (cauchy_z c n))
  simp only [eval_mul, eval_sub, eval_one, eval_X, sub_self, mul_zero, eval_finsetSum, eval_C, eval_pow,
    one_pow, mul_one] at h
  exact h.symm

end finite

lemma tz_nat (m n : ℕ) : (Kron.tz ((m : ℤ) - n) : ℤ) = tri m - (m : ℤ) * n + tri n + n := by
  have h1 := Kron.two_tz ((m : ℤ) - n); have h2 := two_tri m; have h3 := two_tri n
  have : (2 : ℤ) * Kron.tz ((m : ℤ) - n) = 2 * (tri m - (m : ℤ) * n + tri n + n) := by
    rw [h1]; linear_combination -h2 - h3
  linarith

/-- **Finite Jacobi identity** in `L`, `q = T c`:
`(q;q)_n (q;q)_{n-1} = Σ_{m ≤ 2n} (n - m) (-1)^{m+n} q^{(m-n)(m-n-1)/2} [2n choose m]_q`. -/
theorem fin_jacobi_L (c n : ℕ) (hn : 1 ≤ n) :
    qp (T (c : ℤ) : L) n * qp (T (c : ℤ)) (n - 1)
      = ∑ m ∈ range (2 * n + 1), (((n : ℤ) - m : ℤ) : L) * (-1) ^ (m + n)
          * T ((c * Kron.tz ((m : ℤ) - n) : ℕ) : ℤ) * gauss (T (c : ℤ)) (2 * n) m := by
  set W : L := (-1) ^ n * T ((c * n + c * tri n : ℕ) : ℤ) with hW
  have hA : W * ∏ k ∈ range n, (1 - T ((c : ℤ) * k - c * n)) = qp (T (c : ℤ)) n := by
    have hl := left_part 0 c c (by ring) n
    have hrefl : ∏ k ∈ range n, (1 - T ((c : ℤ) * k - c * n) : L)
        = ∏ k ∈ range n, (1 - T (((0 : ℕ) : ℤ) - c * ((k : ℤ) + 1))) := by
      rw [← prod_range_reflect]
      refine prod_congr rfl fun k hk => ?_
      have hk := mem_range.mp hk
      congr 2
      have : ((n - 1 - k : ℕ) : ℤ) = n - 1 - k := by omega
      rw [this]; push_cast; ring
    rw [hrefl, hW, mul_assoc, hl, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp only [neg_one_sq, one_pow, one_mul]
    unfold qp
    refine prod_congr rfl fun k _ => ?_
    rw [T_pow]; congr 2; push_cast; ring
  have hB : ∏ k ∈ range (n - 1), (1 - T ((c : ℤ) * (k + 1)) : L) = qp (T (c : ℤ)) (n - 1) := by
    unfold qp; refine prod_congr rfl fun k _ => ?_; rw [T_pow]; congr 2; push_cast; ring
  have hd : ∀ m : ℕ, W * dm c n m = (-1) ^ (m + n) * T ((c * Kron.tz ((m : ℤ) - n) : ℕ) : ℤ)
      * gauss (T (c : ℤ)) (2 * n) m := fun m => by
    unfold dm
    rw [hW, neg_pow (T (-((c : ℤ) * n)) : L) m, T_pow]
    have ht := tz_nat m n
    have hexp : ((c * n + c * tri n : ℕ) : ℤ) + ((tri m : ℕ) : ℤ) * c + (m : ℤ) * (-((c : ℤ) * n))
        = ((c * Kron.tz ((m : ℤ) - n) : ℕ) : ℤ) := by
      push_cast; rw [ht]; ring
    calc (-1) ^ n * T ((c * n + c * tri n : ℕ) : ℤ) * (T (((tri m : ℕ) : ℤ) * c) * gauss (T (c : ℤ)) (2 * n) m
          * ((-1) ^ m * T ((m : ℤ) * (-((c : ℤ) * n)))))
        = ((-1) ^ m * (-1) ^ n) * (T ((c * n + c * tri n : ℕ) : ℤ) * T (((tri m : ℕ) : ℤ) * c)
          * T ((m : ℤ) * (-((c : ℤ) * n)))) * gauss (T (c : ℤ)) (2 * n) m := by ring
      _ = _ := by rw [← T_add, ← T_add, hexp, ← pow_add]
  have h1 := deriv_identity c n hn
  have h0 := sum_dm c n hn
  rw [hB] at h1
  calc qp (T (c : ℤ) : L) n * qp (T (c : ℤ)) (n - 1)
      = W * (∏ k ∈ range n, (1 - T ((c : ℤ) * k - c * n))) * qp (T (c : ℤ)) (n - 1) := by rw [hA]
    _ = W * ((n : L) * ∑ m ∈ range (2 * n + 1), dm c n m - ∑ m ∈ range (2 * n + 1), dm c n m * (m : L)) := by
        rw [h0, h1]; ring
    _ = ∑ m ∈ range (2 * n + 1), (((n : ℤ) - m : ℤ) : L) * (W * dm c n m) := by
        rw [mul_sum, ← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun m _ => ?_
        push_cast; ring
    _ = _ := by
        refine sum_congr rfl fun m _ => ?_
        rw [hd]; ring

section transfer
open Polynomial

lemma toL_qp (c n : ℕ) : Polynomial.toLaurent (qp (X ^ c : ℤ[X]) n) = qp (T (c : ℤ) : L) n := by
  unfold qp
  simp only [map_prod, map_sub, map_one, map_pow, Polynomial.toLaurent_X, T_pow, mul_one]

/-- **Finite Jacobi identity** in `ℤ[X]` at `q = X^c`. -/
theorem fin_jacobi (c n : ℕ) (hn : 1 ≤ n) :
    qp (X ^ c : ℤ[X]) n * qp (X ^ c) (n - 1)
      = ∑ m ∈ range (2 * n + 1), Polynomial.C (((n : ℤ) - m) * (-1) ^ (m + n))
          * (X ^ (c * Kron.tz ((m : ℤ) - n)) * gauss (X ^ c) (2 * n) m) := by
  apply Polynomial.toLaurent_injective
  rw [map_mul, toL_qp, toL_qp, fin_jacobi_L c n hn, map_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow, toL_gauss, map_sub, map_pow, map_neg,
    map_one, map_natCast, Polynomial.toLaurent_X, T_pow, mul_one]
  push_cast; ring

end transfer

section limit
open Polynomial

lemma stab_qp {c : ℕ} (hc : 1 ≤ c) : Stab (fun n => qp (X ^ c : ℤ[X]) n) := by
  unfold qp
  refine Stab.prod fun k => ?_
  rw [← pow_mul]; exact dvd_factor1 (by nlinarith)

/-- `(q;q)_∞` at `q = X^c`. -/
noncomputable def Es (c : ℕ) : PowerSeries ℤ := lim fun n => qp (X ^ c : ℤ[X]) n

lemma Es_sub_dvd {c : ℕ} (hc : 1 ≤ c) (n : ℕ) : (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) ∣ Es c - ((qp (X ^ c : ℤ[X]) n : ℤ[X]) : PowerSeries ℤ) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, Es, coeff_lim (stab_qp hc) (n := n) (by omega), Polynomial.coeff_coe, sub_self]

lemma coeff_eq_of_dvd {a b : PowerSeries ℤ} {N k : ℕ} (h : (PowerSeries.X : PowerSeries ℤ) ^ k ∣ a - b) (hN : N < k) :
    PowerSeries.coeff N a = PowerSeries.coeff N b := by
  have := (PowerSeries.X_pow_dvd_iff.mp h) N hN
  rwa [map_sub, sub_eq_zero] at this

/-- The coefficient of `X^N` of the right side of `fin_jacobi` times `(q;q)_n`, for `n ≥ 2N + 2`. -/
lemma coeff_rhs {c : ℕ} (hc : 1 ≤ c) (N n : ℕ) (hn : 2 * N + 2 ≤ n) :
    ((∑ m ∈ range (2 * n + 1), Polynomial.C (((n : ℤ) - m) * (-1) ^ (m + n))
          * (X ^ (c * Kron.tz ((m : ℤ) - n)) * gauss (X ^ c) (2 * n) m)) * qp (X ^ c : ℤ[X]) n).coeff N
      = ∑ m ∈ range (2 * n + 1), if c * Kron.tz ((m : ℤ) - n) = N then ((n : ℤ) - m) * (-1) ^ (m + n) else 0 := by
  rw [sum_mul, Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range.mp hm
  rw [show Polynomial.C (((n : ℤ) - m) * (-1) ^ (m + n)) * (X ^ (c * Kron.tz ((m : ℤ) - n)) * gauss (X ^ c) (2 * n) m)
      * qp (X ^ c) n = Polynomial.C (((n : ℤ) - m) * (-1) ^ (m + n))
        * (X ^ (c * Kron.tz ((m : ℤ) - n)) * (gauss (X ^ c) (2 * n) m * qp (X ^ c) n)) by ring]
  have hfar_of : ∀ M' : ℕ, (n : ℤ) - |(m : ℤ) - n| ≤ M' →
      (c * Kron.tz ((m : ℤ) - n) ≤ N → N < c * Kron.tz ((m : ℤ) - n) + c * (M' + 1)) := by
    intro M' hM' he
    have h1 := Kron.tz_ge ((m : ℤ) - n)
    have h2 : Kron.tz ((m : ℤ) - n) ≤ N := le_trans (Nat.le_mul_of_pos_left _ (by omega)) he
    have h3 : M' + 1 ≤ c * (M' + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have : (N : ℤ) < M' + 1 := by push_cast at h1; omega
    omega
  rcases le_or_gt m n with hmn | hmn
  · have hsym := gauss_mul_qp (X ^ c : ℤ[X]) (2 * n) m (by omega)
    have hd := gauss_qp_dvd hc n m m hmn hsym
    rw [← pow_mul] at hd
    exact term_coeff _ _ _ _ _ hd (hfar_of m (by rw [abs_of_nonpos (by omega)]; omega))
  · have hsym : gauss (X ^ c : ℤ[X]) (2 * n) m * qp (X ^ c) (2 * n - m) * qp (X ^ c) (2 * n - (2 * n - m))
        = qp (X ^ c) (2 * n) := by
      have := gauss_mul_qp (X ^ c : ℤ[X]) (2 * n) m (by omega)
      rw [show 2 * n - (2 * n - m) = m by omega, ← this]; ring
    have hd := gauss_qp_dvd hc n (2 * n - m) m (by omega) hsym
    rw [← pow_mul] at hd
    exact term_coeff _ _ _ _ _ hd (hfar_of (2 * n - m) (by rw [abs_of_pos (by omega)]; omega))

lemma negpow_nat (k : ℕ) : ((-1 : ℤ) ^ k) = if k % 2 = 0 then 1 else -1 := by
  split_ifs with h
  · exact (Nat.even_iff.mpr h).neg_one_pow
  · exact (Nat.odd_iff.mpr (by omega)).neg_one_pow

lemma coeff_J_term (c : ℕ) (s : ℤ) (N : ℕ) :
    PowerSeries.coeff N (((s + 1 : ℤ) : PowerSeries ℤ) * Kron.θ c (-s))
      = if c * Kron.tz (-s) = N then (s + 1) * (-1) ^ s.natAbs else 0 := by
  have : ((s + 1 : ℤ) : PowerSeries ℤ) * Kron.θ c (-s)
      = PowerSeries.C ((s + 1) * (-1) ^ s.natAbs) * PowerSeries.X ^ (c * Kron.tz (-s)) := by
    rw [Kron.θ, Kron.sg, Int.natAbs_neg, map_mul, map_pow, map_neg, map_one,
      show ((s + 1 : ℤ) : PowerSeries ℤ) = PowerSeries.C (s + 1) from (map_intCast (PowerSeries.C (R := ℤ)) (s + 1)).symm]; ring
  rw [this, PowerSeries.coeff_C_mul_X_pow]
  split_ifs <;> first | rfl | omega

lemma J_summable {c : ℕ} (hc : 1 ≤ c) : Summable fun s : ℤ => ((s + 1 : ℤ) : PowerSeries ℤ) * Kron.θ c (-s) := by
  refine Kron.summable_of_coeff fun N => ⟨Icc (-(N : ℤ) - 1) (N + 1), fun s hs => ?_⟩
  rw [mem_Icc] at hs
  have hfar : (N : ℤ) + 1 < |-s| := by rw [abs_neg]; cases abs_cases s <;> omega
  rw [Kron.θ, show ((s + 1 : ℤ) : PowerSeries ℤ) * (Kron.sg (-s) * PowerSeries.X ^ (c * Kron.tz (-s)))
    = PowerSeries.X ^ (c * Kron.tz (-s)) * (((s + 1 : ℤ) : PowerSeries ℤ) * Kron.sg (-s)) by ring]
  exact Kron.far hc hfar _

/-- **Jacobi's identity** `(q;q)_∞³ = Σ_s (s+1) (-1)^s q^{s(s+1)/2}` at `q = X^c`. -/
theorem Es_cube {c : ℕ} (hc : 1 ≤ c) : Es c ^ 3 = Kron.J c := by
  ext N
  set n := 2 * N + 2 with hn_def
  have hn : 1 ≤ n := by omega
  -- left side
  have hd : ∀ k, n ≤ k + 1 → (PowerSeries.X : PowerSeries ℤ) ^ n ∣ Es c - ((qp (X ^ c : ℤ[X]) k : ℤ[X]) : PowerSeries ℤ) :=
    fun k hk => (pow_dvd_pow _ hk).trans (Es_sub_dvd hc k)
  set P : PowerSeries ℤ := ((qp (X ^ c : ℤ[X]) n : ℤ[X]) : PowerSeries ℤ)
  set Q : PowerSeries ℤ := ((qp (X ^ c : ℤ[X]) (n - 1) : ℤ[X]) : PowerSeries ℤ)
  have hcube : (PowerSeries.X : PowerSeries ℤ) ^ n ∣ Es c ^ 3 - P * Q * P := by
    have e : Es c ^ 3 - P * Q * P = (Es c - P) * Es c ^ 2 + P * (Es c - Q) * Es c + P * Q * (Es c - P) := by ring
    rw [e]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (hd n (by omega)) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hd (n - 1) (by omega)) _) _))
      (dvd_mul_of_dvd_right (hd n (by omega)) _)
  rw [coeff_eq_of_dvd hcube (by omega)]
  have hPQP : P * Q * P = ((qp (X ^ c : ℤ[X]) n * qp (X ^ c) (n - 1) * qp (X ^ c) n : ℤ[X]) : PowerSeries ℤ) := by
    simp only [P, Q, Polynomial.coe_mul]
  rw [hPQP, Polynomial.coeff_coe, fin_jacobi c n hn, coeff_rhs hc N n (by omega)]
  -- right side
  unfold Kron.J
  rw [Kron.coeff_tsum (J_summable hc)]
  simp only [coeff_J_term]
  have hinj : Set.InjOn (fun m : ℕ => (m : ℤ) - n - 1) (range (2 * n + 1) : Set ℕ) := fun a _ b _ h => by
    simp only at h; omega
  rw [tsum_eq_sum (s := (range (2 * n + 1)).image (fun m : ℕ => (m : ℤ) - n - 1)), sum_image hinj]
  · refine sum_congr rfl fun m hm => ?_
    have hm := mem_range.mp hm
    have htz : Kron.tz (-((m : ℤ) - n - 1)) = Kron.tz ((m : ℤ) - n) := by
      rw [show -((m : ℤ) - n - 1) = 1 - ((m : ℤ) - n) by ring, Kron.tz_one_sub]
    rw [htz]
    split_ifs
    · rw [negpow_nat, negpow_nat]
      have h2 : ((m : ℤ) - n - 1).natAbs % 2 = 0 ↔ ¬ (m + n) % 2 = 0 := by omega
      by_cases hp : (m + n) % 2 = 0
      · rw [if_pos hp, if_neg (by rwa [h2, not_not])]; ring
      · rw [if_neg hp, if_pos (h2.mpr hp)]; ring
    · rfl
  · intro s hs
    rw [if_neg]
    intro he
    apply hs
    rw [mem_image]
    have h1 := Kron.tz_ge (-s)
    have h2 : Kron.tz (-s) ≤ N := le_trans (Nat.le_mul_of_pos_left _ (by omega)) he.le
    rw [abs_neg] at h1
    refine ⟨(s + n + 1).toNat, mem_range.mpr (by cases abs_cases s <;> omega), by cases abs_cases s <;> omega⟩

end limit

end Jac
