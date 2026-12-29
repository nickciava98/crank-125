import Pi.DissectBase
import Mathlib.RingTheory.PowerSeries.Inverse
/-!
From truncated products to formal power series: a sequence of polynomials whose consecutive differences are divisible
by `X^(n+1)` has a limit in `R⟦X⟧`, limits are multiplicative, and the truncated identities of `DissectBase` become
identities of formal power series.
-/
namespace Triple
open Finset Polynomial

section lim
variable {R : Type*} [CommRing R]

/-- Coefficients up to `n` are fixed from `f n` on. -/
def Stab (f : ℕ → R[X]) : Prop := ∀ n, X ^ (n + 1) ∣ f (n + 1) - f n

lemma Stab.dvd {f : ℕ → R[X]} (hf : Stab f) (n : ℕ) : ∀ m, n ≤ m → X ^ (n + 1) ∣ f m - f n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : X ^ (n + 1) ∣ f (m + 1) - f m := (pow_dvd_pow X (by omega)).trans (hf m)
    have := dvd_add h1 ih
    rwa [sub_add_sub_cancel] at this

lemma Stab.coeff_eq {f : ℕ → R[X]} (hf : Stab f) {N n m : ℕ} (hN : N ≤ n) (hm : n ≤ m) :
    (f m).coeff N = (f n).coeff N := by
  have h := (X_pow_dvd_iff.mp (hf.dvd n m hm))
  obtain ⟨g, hg⟩ := hf.dvd n m hm
  have := congrArg (fun p => p.coeff N) hg
  simp only [coeff_sub, coeff_X_pow_mul', if_neg (show ¬ (n + 1 ≤ N) by omega)] at this
  exact sub_eq_zero.mp this

lemma Stab.mul {f g : ℕ → R[X]} (hf : Stab f) (hg : Stab g) : Stab (fun n => f n * g n) := by
  intro n
  have : f (n + 1) * g (n + 1) - f n * g n = f (n + 1) * (g (n + 1) - g n) + (f (n + 1) - f n) * g n := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_right (hg n) _) (dvd_mul_of_dvd_left (hf n) _)

lemma Stab.map {S : Type*} [CommRing S] (φ : R →+* S) {f : ℕ → R[X]} (hf : Stab f) :
    Stab (fun n => (f n).map φ) := by
  intro n
  obtain ⟨g, hg⟩ := hf n
  exact ⟨g.map φ, by rw [← Polynomial.map_sub, hg, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]⟩

lemma Stab.prod {u : ℕ → R[X]} (hu : ∀ k, X ^ (k + 1) ∣ u k - 1) : Stab (fun n => ∏ k ∈ range n, u k) := by
  intro n
  simp only
  rw [prod_range_succ, show (∏ k ∈ range n, u k) * u n - ∏ k ∈ range n, u k = (∏ k ∈ range n, u k) * (u n - 1) by ring]
  exact dvd_mul_of_dvd_right (hu n) _

/-- The limit of a stable sequence. -/
noncomputable def lim (f : ℕ → R[X]) : PowerSeries R := PowerSeries.mk fun N => (f N).coeff N

lemma coeff_lim {f : ℕ → R[X]} (hf : Stab f) {N n : ℕ} (h : N ≤ n) : PowerSeries.coeff N (lim f) = (f n).coeff N := by
  rw [lim, PowerSeries.coeff_mk, hf.coeff_eq le_rfl h]

lemma lim_mul {f g : ℕ → R[X]} (hf : Stab f) (hg : Stab g) : lim (fun n => f n * g n) = lim f * lim g := by
  ext N
  rw [coeff_lim (hf.mul hg) le_rfl, PowerSeries.coeff_mul, Polynomial.coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  rw [coeff_lim hf (n := N) (by omega), coeff_lim hg (n := N) (by omega)]


end lim

section series
variable {R : Type*} [CommRing R]

lemma dvd_mul_sub_one {m : ℕ} {a b : R[X]} (ha : X ^ m ∣ a - 1) (hb : X ^ m ∣ b - 1) : X ^ m ∣ a * b - 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact dvd_add (dvd_mul_of_dvd_right hb _) ha

lemma dvd_factor {m e : ℕ} (c : R[X]) (h : m ≤ e) : X ^ m ∣ (1 - c * X ^ e) - 1 := by
  rw [show (1 - c * X ^ e) - 1 = -c * X ^ e by ring]
  exact dvd_mul_of_dvd_right (pow_dvd_pow X h) _

lemma dvd_factor1 {m e : ℕ} (h : m ≤ e) : X ^ m ∣ (1 - X ^ e : R[X]) - 1 := by
  simpa using dvd_factor (1 : R[X]) h

lemma stab_Q3 (ζ : R) : Stab (Q3 ζ) := by
  unfold Q3
  exact Stab.prod fun k => dvd_mul_sub_one (dvd_mul_sub_one (dvd_factor _ le_rfl) (dvd_factor _ le_rfl))
    (dvd_factor1 le_rfl)

lemma stab_D2 (ζ : R) : Stab (D2 ζ) := by
  unfold D2
  exact Stab.prod fun k => dvd_mul_sub_one (dvd_factor _ le_rfl) (dvd_factor _ le_rfl)

lemma stab_E5 : Stab (fun n => ∏ k ∈ range n, (1 - X ^ (5 * (k + 1)) : R[X])) :=
  Stab.prod fun k => dvd_factor1 (by omega)

lemma stab_P25 (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 24) : Stab (P25 a) := by
  unfold P25
  exact Stab.prod fun k => dvd_mul_sub_one (dvd_mul_sub_one (dvd_factor1 (by omega)) (dvd_factor1 (by omega)))
    (dvd_factor1 (by omega))

/-- `(x;x)_∞ (ζ²x;x)_∞ (ζ⁻²x;x)_∞` as a formal power series. -/
noncomputable def Q3s (ζ : R) : PowerSeries R := lim (Q3 ζ)
/-- `(ζx;x)_∞ (ζ⁻¹x;x)_∞`. -/
noncomputable def D2s (ζ : R) : PowerSeries R := lim (D2 ζ)
/-- `(x⁵;x⁵)_∞`. -/
noncomputable def E5s : PowerSeries R := lim fun n => ∏ k ∈ range n, (1 - X ^ (5 * (k + 1)) : R[X])
/-- `f(-x^a, -x^{25-a}) = (x^a, x^{25-a}, x^25; x^25)_∞` over `R`. -/
noncomputable def P25s (a : ℕ) : PowerSeries R := lim fun n => (P25 a n).map (Int.castRingHom R)

/-- **`(x;x)(ζ²x;x)(ζ⁻²x;x) · (ζx;x)(ζ⁻¹x;x) = (x⁵;x⁵)`** in `R⟦X⟧`, for `1 + ζ + … + ζ⁴ = 0`. -/
theorem Q3s_mul_D2s (ζ : R) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) : Q3s ζ * D2s ζ = (E5s : PowerSeries R) := by
  rw [Q3s, D2s, E5s, ← lim_mul (stab_Q3 ζ) (stab_D2 ζ)]
  simp only [Q3_mul_D2 ζ hs]

lemma coeff_zero_prod {u : ℕ → R[X]} (hu : ∀ k, X ^ (k + 1) ∣ u k - 1) (n : ℕ) :
    (∏ k ∈ range n, u k).coeff 0 = 1 := by
  have h : X ^ 1 ∣ (∏ k ∈ range n, u k) - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ]
      exact dvd_mul_sub_one ih ((pow_dvd_pow X (by omega)).trans (hu n))
  obtain ⟨g, hg⟩ := h
  have := congrArg (fun p => p.coeff 0) hg
  simp only [coeff_sub, Polynomial.coeff_one, pow_one, coeff_X_mul_zero] at this
  exact sub_eq_zero.mp this

/-- **5-dissection** `(x;x)(ζ²x;x)(ζ⁻²x;x) = f(-x¹⁰,-x¹⁵) + (ζ + ζ⁻¹)·x·f(-x⁵,-x²⁰)` in `R⟦X⟧`, for `1 + ζ + … + ζ⁴ = 0`. -/
theorem dissect_series (ζ : R) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    Q3s ζ = P25s 10 + PowerSeries.C (ζ + ζ ^ 4) * PowerSeries.X * P25s 5 := by
  have s10 := (stab_P25 10 (by norm_num) (by norm_num)).map (Int.castRingHom R)
  have s5 := (stab_P25 5 (by norm_num) (by norm_num)).map (Int.castRingHom R)
  ext N
  rcases N with _ | N
  · rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, Q3s, P25s,
      coeff_lim (stab_Q3 ζ) (le_refl 0), coeff_lim s10 (le_refl 0), coeff_map, Q3, P25]
    rw [coeff_zero_prod (fun k => dvd_mul_sub_one (dvd_mul_sub_one (dvd_factor _ le_rfl) (dvd_factor _ le_rfl))
      (dvd_factor1 le_rfl)), coeff_zero_prod (fun k => dvd_mul_sub_one (dvd_mul_sub_one (dvd_factor1 (by omega))
      (dvd_factor1 (by omega))) (dvd_factor1 (by omega)))]
    simp
  · rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, Q3s, P25s, P25s,
      coeff_lim (stab_Q3 ζ) (n := 2 * (N + 1) + 2) (by omega), coeff_lim s10 (n := 2 * (N + 1) + 2) (by omega),
      coeff_lim s5 (n := 2 * (N + 1) + 2) (by omega), coeff_map, coeff_map,
      dissect_Q3_ring ζ hs (N + 1) (2 * (N + 1) + 2) (by omega) le_rfl]
    simp
lemma constantCoeff_D2s (ζ : R) : PowerSeries.constantCoeff (D2s ζ) = ((1 : Rˣ) : R) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, D2s, coeff_lim (stab_D2 ζ) (le_refl 0), D2]
  simp

/-- **`(x;x)(ζ²x;x)(ζ⁻²x;x) = (x⁵;x⁵) / ((ζx;x)(ζ⁻¹x;x))`** in `R⟦X⟧` (the inverse exists: constant term 1). -/
theorem Q3s_eq_div (ζ : R) (hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    Q3s ζ = E5s * PowerSeries.invOfUnit (D2s ζ) 1 := by
  rw [← Q3s_mul_D2s ζ hs, mul_assoc, PowerSeries.mul_invOfUnit _ _ (constantCoeff_D2s ζ), mul_one]
end series
end Triple
