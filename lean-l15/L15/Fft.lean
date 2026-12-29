import Mathlib
import L15Fast.Fft
/-! # L15: correctness of the DFT -/
namespace L15
open Finset

/-- `Σ_k b_k x_k` over the `D` lowest base-5 digits. -/
def dot : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | D + 1, b, x => (b % 5) * (x % 5) + dot D (b / 5) (x / 5)

theorem sum_range_five_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ N, ∑ x ∈ range (5 * N), f x = ∑ j ∈ range 5, ∑ y ∈ range N, f (j + 5 * y)
  | 0 => by simp
  | N + 1 => by
    rw [show 5 * (N + 1) = 5 * N + 5 by ring, sum_range_add, sum_range_five_mul f N]
    simp only [sum_range_succ, add_mul, mul_one]
    simp only [sum_range_zero, zero_add]
    abel_nf

theorem getD_ofFn {n : Nat} (f : Fin n → Nat) (i : Nat) (h : i < n) : (Array.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- **The DFT.** With `wp[e] = w^e mod Q` for `e < 5` and `w^5 ≡ 1 (mod Q)`, entry `b` of `fft Q wp D H` is
`Σ_{x < 5^D} H[x] · w^(dot D b x) mod Q`. -/
theorem fft_spec (Q w : Nat) (wp : Array Nat) (hwp : ∀ e < 5, wp.getD e 0 = w ^ e % Q) (hw5 : w ^ 5 % Q = 1 % Q) :
    ∀ D (H : Array Nat) b, b < 5 ^ D →
      (fft Q wp D H).getD b 0 = (∑ x ∈ range (5 ^ D), H.getD x 0 * w ^ (dot D b x)) % Q
  | 0, H, b, hb => by
    have : b = 0 := by simpa using hb
    subst this
    simp [fft, dot]
  | D + 1, H, b, hb => by
    have hM : b < 5 * 5 ^ D := by rw [pow_succ] at hb; linarith
    have hc : b / 5 < 5 ^ D := by omega
    have hw5' : (w : ZMod Q) ^ 5 = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' (w ^ 5) 1 Q).mpr hw5; push_cast at this; exact this
    have hred : ∀ e : ℕ, (w : ZMod Q) ^ (e % 5) = (w : ZMod Q) ^ e := by
      intro e; conv_rhs => rw [← Nat.mod_add_div e 5, pow_add, pow_mul, hw5', one_pow, mul_one]
    have hcomb : (fft Q wp (D + 1) H).getD b 0 = (∑ j ∈ range 5, wp.getD (j * (b % 5) % 5) 0 *
        (fft Q wp D (gather H j (5 ^ D))).getD (b / 5) 0) % Q := by
      simp only [fft]
      rw [comb, getD_ofFn _ _ hM]
      simp only [sum_range_succ, sum_range_zero, zero_add, zero_mul, Nat.zero_mod, one_mul]
    rw [hcomb, ← ZMod.natCast_eq_natCast_iff']
    push_cast [ZMod.natCast_mod]
    rw [pow_succ, mul_comm (5 ^ D) 5, sum_range_five_mul _ (5 ^ D)]
    apply sum_congr rfl
    intro j hj
    have hj5 := mem_range.mp hj
    rw [fft_spec Q w wp hwp hw5 D _ _ hc, hwp _ (Nat.mod_lt _ (by norm_num))]
    push_cast [ZMod.natCast_mod]
    rw [hred, mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [gather, getD_ofFn _ _ (mem_range.mp hy)]
    simp only [dot]
    rw [show (j + 5 * y) % 5 = j by omega, show (j + 5 * y) / 5 = y by omega, pow_add, mul_comm j (b % 5)]
    ring

end L15
