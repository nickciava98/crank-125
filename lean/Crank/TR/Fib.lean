import Mathlib
/-!
**Lemma F** (ramo T §2), la parte che serve alla prova: `F(km) ≡ k·F(m)·F(m−1)^{k−1} (mod F(m)²)`; quindi se `t ∣ F(m)`
allora `t·F(m) ∣ F(tm)`, e `t^a ∣ F(z·t^{a−1})` se `t ∣ F(z)`. Per `t = 5, 7, 11` e `z = 5, 8, 10`: `t^a ∣ F(z(t^a))`.
-/
namespace Crank.TR

/-- Lo sviluppo di `F(km)` modulo `F(m)²` (con `k+1` al posto di `k` e `m+1` al posto di `m`). -/
theorem fib_mul_expand (m : ℕ) : ∀ k : ℕ, ∃ c d : ℕ,
    Nat.fib ((k + 1) * (m + 1)) = (k + 1) * Nat.fib (m + 1) * Nat.fib m ^ k + Nat.fib (m + 1) ^ 2 * c ∧
    Nat.fib ((k + 1) * (m + 1) - 1) = Nat.fib m ^ (k + 1) + Nat.fib (m + 1) ^ 2 * d
  | 0 => ⟨0, 0, by simp, by simp⟩
  | k + 1 => by
    obtain ⟨c, d, hc, hd⟩ := fib_mul_expand m k
    set x := Nat.fib (m + 1)
    set y := Nat.fib m
    set j := (k + 1) * (m + 1) - 1 with hj
    have hj1 : (k + 1) * (m + 1) = j + 1 := by
      have : 1 ≤ (k + 1) * (m + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have e1 : (k + 1 + 1) * (m + 1) = (j + 1) + m + 1 := by rw [Nat.add_mul, hj1]; ring
    have e2 : (k + 1 + 1) * (m + 1) - 1 = j + m + 1 := by rw [e1]; omega
    have hF : Nat.fib (j + 1) = (k + 1) * x * y ^ k + x ^ 2 * c := by rw [← hj1]; exact hc
    have hG : Nat.fib j = y ^ (k + 1) + x ^ 2 * d := hd
    have hF1 : Nat.fib (j + 1 + 1) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
    refine ⟨(k + 1) * y ^ k + x * c + c * y + x * d, d * y + (k + 1) * y ^ k + x * c, ?_, ?_⟩
    · rw [e1, Nat.fib_add (j + 1) m, hF1, hF, hG]
      ring
    · rw [e2, Nat.fib_add j m, hF, hG]
      ring

/-- Se `t ∣ F(m)`, allora `t·F(m) ∣ F(tm)`. -/
theorem dvd_fib_mul (t m : ℕ) (ht : 1 ≤ t) (hm : 1 ≤ m) (h : t ∣ Nat.fib m) : t * Nat.fib m ∣ Nat.fib (t * m) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨c, d, hc, -⟩ := fib_mul_expand m' k
  rw [hc]
  apply dvd_add
  · exact ⟨Nat.fib m' ^ k, by ring⟩
  · obtain ⟨u, hu⟩ := h
    exact ⟨u * c, by rw [hu]; ring⟩

/-- `t^(a+1) ∣ F(z·t^a)` se `t ∣ F(z)`. -/
theorem pow_dvd_fib (t z : ℕ) (ht : 1 ≤ t) (hz : 1 ≤ z) (h : t ∣ Nat.fib z) :
    ∀ a : ℕ, t ^ (a + 1) ∣ Nat.fib (z * t ^ a)
  | 0 => by simpa using h
  | a + 1 => by
    have ih := pow_dvd_fib t z ht hz h a
    have hm : 1 ≤ z * t ^ a := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h1 : t ∣ Nat.fib (z * t ^ a) := dvd_trans (dvd_pow_self t (by omega)) ih
    have h2 := dvd_fib_mul t (z * t ^ a) ht hm h1
    have e : t * (z * t ^ a) = z * t ^ (a + 1) := by ring
    rw [e] at h2
    exact dvd_trans (by rw [pow_succ']; exact Nat.mul_dvd_mul_left t ih) h2

/-- Il primo indice di Fibonacci divisibile per `t` (`t = 5, 7, 11`). -/
def z1 (t : ℕ) : ℕ := if t = 5 then 5 else if t = 7 then 8 else 10

/-- `z(t^a) = z(t)·t^(a−1)`. -/
def zt (t a : ℕ) : ℕ := z1 t * t ^ (a - 1)

theorem dvd_fib_zt (t a : ℕ) (ht : t = 5 ∨ t = 7 ∨ t = 11) (ha : 1 ≤ a) : t ^ a ∣ Nat.fib (zt t a) := by
  have hz : t ∣ Nat.fib (z1 t) := by
    rcases ht with rfl | rfl | rfl <;> decide
  have h := pow_dvd_fib t (z1 t) (by omega) (by unfold z1; split_ifs <;> omega) hz (a - 1)
  rwa [show a - 1 + 1 = a by omega] at h

end Crank.TR
