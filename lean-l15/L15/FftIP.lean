import Mathlib
import L15.Fft
import L15Fast2
/-! # L15: correctness of the in-place DFT `fftIP` (one axis at a time); `fftSafe = fft` -/
namespace L15
open Finset

theorem getD_setIB (xs : Array ℕ) (i j a : ℕ) :
    (xs.setIfInBounds i a).getD j 0 = if i = j ∧ i < xs.size then a else xs.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : i = j
  · subst h1; by_cases h2 : i < xs.size <;> simp [h2]
  · simp [h1]

theorem size_grp5 (Q : ℕ) (wp : Array ℕ) (s i : ℕ) (H : Array ℕ) : (grp5 Q wp s i H).size = H.size := by
  simp [grp5]

theorem grp5_in (Q : ℕ) (wp : Array ℕ) (s i0 : ℕ) (H : Array ℕ) (hs : 0 < s) (hN : i0 + 4 * s < H.size)
    (d : ℕ) (hd : d < 5) :
    (grp5 Q wp s i0 H).getD (i0 + d * s) 0 = dft5 Q wp d (H.getD i0 0) (H.getD (i0 + s) 0) (H.getD (i0 + 2 * s) 0)
      (H.getD (i0 + 3 * s) 0) (H.getD (i0 + 4 * s) 0) := by
  simp only [grp5, getD_setIB, Array.size_setIfInBounds]
  interval_cases d <;> split_ifs <;> first | rfl | omega

theorem grp5_out (Q : ℕ) (wp : Array ℕ) (s i0 : ℕ) (H : Array ℕ) (j : ℕ) (hj : ∀ d < 5, j ≠ i0 + d * s) :
    (grp5 Q wp s i0 H).getD j 0 = H.getD j 0 := by
  have h0 := hj 0 (by norm_num); have h1 := hj 1 (by norm_num); have h2 := hj 2 (by norm_num)
  have h3 := hj 3 (by norm_num); have h4 := hj 4 (by norm_num)
  simp only [grp5, getD_setIB, Array.size_setIfInBounds]
  split_ifs <;> first | rfl | omega

/-- The group of index `i` for the axis of stride `s`. -/
def grpOf (s i : ℕ) : ℕ := i / (5 * s) * s + i % s

theorem divmod_of (s a e : ℕ) (he : e < s) : (a * s + e) / s = a ∧ (a * s + e) % s = e := by
  have hs : 0 < s := by omega
  exact (Nat.div_mod_unique hs).mpr ⟨by ring, he⟩

/-- Every index is `gbase` of its group plus its digit times the stride. -/
theorem dm5 (s A d e : ℕ) (hd : d < 5) (he : e < s) :
    ((A * 5 + d) * s + e) / (5 * s) = A ∧ ((A * 5 + d) * s + e) % s = e ∧ ((A * 5 + d) * s + e) / s % 5 = d := by
  have hs : 0 < s := by omega
  have hds : d * s ≤ 4 * s := Nat.mul_le_mul_right s (by omega)
  obtain ⟨hq, hr⟩ := divmod_of s (A * 5 + d) e he
  refine ⟨?_, hr, ?_⟩
  · exact ((Nat.div_mod_unique (show 0 < 5 * s by omega) (c := d * s + e) (d := A)).mpr ⟨by ring, by omega⟩).1
  · rw [hq, Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hd

theorem gbase_of (s A e : ℕ) (he : e < s) : gbase s (A * s + e) = A * (5 * s) + e := by
  obtain ⟨hq, hr⟩ := divmod_of s A e he
  simp only [gbase, hq, hr]

/-- Every index is `gbase` of its group plus its digit times the stride. -/
theorem decomp (s i : ℕ) (hs : 0 < s) :
    gbase s (grpOf s i) + i / s % 5 * s = i ∧ i / s % 5 < 5 := by
  refine ⟨?_, Nat.mod_lt _ (by norm_num)⟩
  obtain ⟨A, d, e, hd, he, rfl⟩ : ∃ A d e, d < 5 ∧ e < s ∧ i = (A * 5 + d) * s + e :=
    ⟨i / s / 5, i / s % 5, i % s, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ hs,
      by rw [Nat.div_add_mod' (i / s) 5, Nat.div_add_mod' i s]⟩
  obtain ⟨h1, h2, h3⟩ := dm5 s A d e hd he
  simp only [grpOf, h1, h2, h3, gbase_of s A e he]
  ring

theorem grp_base (s m d : ℕ) (hs : 0 < s) (hd : d < 5) :
    grpOf s (gbase s m + d * s) = m ∧ (gbase s m + d * s) / s % 5 = d := by
  have he : m % s < s := Nat.mod_lt _ hs
  have h0 : gbase s m + d * s = (m / s * 5 + d) * s + m % s := by simp only [gbase]; ring
  obtain ⟨h1, h2, h3⟩ := dm5 s (m / s) d (m % s) hd he
  rw [h0]
  refine ⟨?_, h3⟩
  simp only [grpOf, h1, h2]
  exact Nat.div_add_mod' m s

theorem grp_lt (s R i : ℕ) (hs : 0 < s) (hi : i < 5 * s * R) : grpOf s i < s * R := by
  have hA : i / (5 * s) < R := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
  have he : i % s < s := Nat.mod_lt _ hs
  have : (i / (5 * s) + 1) * s ≤ R * s := Nat.mul_le_mul_right s hA
  simp only [grpOf]; nlinarith

theorem base_lt (s R m : ℕ) (hs : 0 < s) (hm : m < s * R) : gbase s m + 4 * s < 5 * s * R := by
  have hA : m / s < R := (Nat.div_lt_iff_lt_mul hs).mpr (by linarith)
  have he : m % s < s := Nat.mod_lt _ hs
  have : (m / s + 1) * (5 * s) ≤ R * (5 * s) := Nat.mul_le_mul_right _ hA
  simp only [gbase]; nlinarith

/-- **One axis.** After the groups `m, …, m + c − 1`, an index of those groups holds the 5-point DFT of its group in
`H` at its digit, the other indices are unchanged. -/
theorem axisLoop_spec (Q : ℕ) (wp : Array ℕ) (s R : ℕ) (hs : 0 < s) :
    ∀ c m (H : Array ℕ), H.size = 5 * s * R → m + c ≤ s * R →
      (axisLoop Q wp s c m H).size = 5 * s * R ∧ ∀ i < 5 * s * R, (axisLoop Q wp s c m H).getD i 0 =
        if m ≤ grpOf s i ∧ grpOf s i < m + c then
          dft5 Q wp (i / s % 5) (H.getD (gbase s (grpOf s i)) 0) (H.getD (gbase s (grpOf s i) + s) 0)
            (H.getD (gbase s (grpOf s i) + 2 * s) 0) (H.getD (gbase s (grpOf s i) + 3 * s) 0)
            (H.getD (gbase s (grpOf s i) + 4 * s) 0)
        else H.getD i 0
  | 0, m, H, hH, _ => ⟨hH, fun i _ => by rw [if_neg (by omega)]; rfl⟩
  | c + 1, m, H, hH, hc => by
    have hb := base_lt s R m hs (by omega)
    set H' := grp5 Q wp s (gbase s m) H
    have hH' : H'.size = 5 * s * R := by rw [size_grp5, hH]
    obtain ⟨hsz, hent⟩ := axisLoop_spec Q wp s R hs c (m + 1) H' hH' (by omega)
    refine ⟨hsz, fun i hi => ?_⟩
    simp only [axisLoop]
    rw [hent i hi]
    obtain ⟨hdec, hd5⟩ := decomp s i hs
    -- entries of a group `g ≠ m` are not touched
    have hout : ∀ g, g ≠ m → ∀ d < 5, H'.getD (gbase s g + d * s) 0 = H.getD (gbase s g + d * s) 0 := by
      intro g hg d hd
      apply grp5_out
      intro d' hd' heq
      have h1 := (grp_base s g d hs hd).1
      have h2 := (grp_base s m d' hs hd').1
      rw [heq] at h1; exact hg (h1.symm.trans h2)
    by_cases hg : grpOf s i = m
    · rw [if_neg (by omega), if_pos (by omega)]
      have := grp5_in Q wp s (gbase s m) H hs (by omega) (i / s % 5) hd5
      rw [hg] at hdec
      simp only [H'] at *
      rw [hdec] at this
      rw [this, hg]
    · by_cases hin : m + 1 ≤ grpOf s i ∧ grpOf s i < m + 1 + c
      · rw [if_pos hin, if_pos (by omega)]
        have e0 := hout _ hg 0 (by norm_num); have e1 := hout _ hg 1 (by norm_num)
        have e2 := hout _ hg 2 (by norm_num); have e3 := hout _ hg 3 (by norm_num)
        have e4 := hout _ hg 4 (by norm_num)
        simp only [zero_mul, add_zero, one_mul] at e0 e1 e2 e3 e4
        rw [e0, e1, e2, e3, e4]
      · rw [if_neg hin, if_neg (by omega)]
        apply grp5_out
        intro d hd heq
        have := (grp_base s m d hs hd).1
        rw [← heq] at this; exact hg this

/-- The value of a 5-point DFT in `ZMod Q`. -/
theorem dft5_cast (Q w : ℕ) (wp : Array ℕ) (hwp : ∀ e < 5, wp.getD e 0 = w ^ e % Q) (hw5 : w ^ 5 % Q = 1 % Q)
    (b a0 a1 a2 a3 a4 : ℕ) :
    ((dft5 Q wp b a0 a1 a2 a3 a4 : ℕ) : ZMod Q) =
      ∑ y ∈ range 5, (([a0, a1, a2, a3, a4].getD y 0 : ℕ) : ZMod Q) * (w : ZMod Q) ^ (b % 5 * y) := by
  have hw5' : (w : ZMod Q) ^ 5 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' (w ^ 5) 1 Q).mpr hw5; push_cast at this; exact this
  have hred : ∀ e : ℕ, (w : ZMod Q) ^ (e % 5) = (w : ZMod Q) ^ e := by
    intro e; conv_rhs => rw [← Nat.mod_add_div e 5, pow_add, pow_mul, hw5', one_pow, mul_one]
  have hk : ∀ k : ℕ, (w : ZMod Q) ^ (b % 5 * k) = (w : ZMod Q) ^ (b * k) := by
    intro k; rw [← hred (b % 5 * k), ← hred (b * k), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hk' : ∀ k : ℕ, (w : ZMod Q) ^ (k * b % 5) = (w : ZMod Q) ^ (b * k) := by
    intro k; rw [hred, mul_comm]
  simp only [dft5]
  rw [hwp _ (Nat.mod_lt _ (by norm_num)), hwp _ (Nat.mod_lt _ (by norm_num)), hwp _ (Nat.mod_lt _ (by norm_num)),
    hwp _ (Nat.mod_lt _ (by norm_num))]
  push_cast [ZMod.natCast_mod]
  simp only [sum_range_succ, sum_range_zero, List.getD_cons_zero, List.getD_cons_succ, hk, hk', hred]
  ring

theorem pow_split (D k : ℕ) (hk : k + 1 ≤ D) :
    5 ^ D = 5 * 5 ^ (D - (k + 1)) * 5 ^ k ∧ 5 ^ (D - 1) = 5 ^ (D - (k + 1)) * 5 ^ k ∧
      5 ^ (D - k) = 5 * 5 ^ (D - (k + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_succ', ← pow_add]; congr 1; omega
  · rw [← pow_add]; congr 1; omega
  · rw [← pow_succ']; congr 1; omega

theorem list5_getD (b0 b1 b2 b3 b4 : ℕ) (f : ℕ → ℕ) (h0 : b0 = f 0) (h1 : b1 = f 1) (h2 : b2 = f 2) (h3 : b3 = f 3)
    (h4 : b4 = f 4) : ∀ y < 5, [b0, b1, b2, b3, b4].getD y 0 = f y := by
  intro y hy; interval_cases y <;> simp [h0, h1, h2, h3, h4]

/-- **The axes.** After `k` axes (strides `5^(D−1), …, 5^(D−k)`), entry `i` is the DFT over the top `k` digits. -/
theorem fftIPgo_spec (Q w : ℕ) (wp : Array ℕ) (hwp : ∀ e < 5, wp.getD e 0 = w ^ e % Q) (hw5 : w ^ 5 % Q = 1 % Q)
    (D : ℕ) : ∀ k ≤ D, ∀ H : Array ℕ, H.size = 5 ^ D →
      (fftIPgo Q wp D k H).size = 5 ^ D ∧ ∀ i < 5 ^ D, (((fftIPgo Q wp D k H).getD i 0 : ℕ) : ZMod Q) =
        ∑ z ∈ range (5 ^ k), ((H.getD (i % 5 ^ (D - k) + 5 ^ (D - k) * z) 0 : ℕ) : ZMod Q) *
          (w : ZMod Q) ^ (dot k (i / 5 ^ (D - k)) z)
  | 0, _, H, hH => by
    refine ⟨hH, fun i hi => ?_⟩
    simp [fftIPgo, dot, Nat.mod_eq_of_lt hi]
  | k + 1, hk, H, hH => by
    obtain ⟨hN, hG, hS⟩ := pow_split D k hk
    set s := 5 ^ (D - (k + 1)) with hs_def
    have hs : 0 < s := by positivity
    obtain ⟨hEsz, hE⟩ := fftIPgo_spec Q w wp hwp hw5 D k (by omega) H hH
    set E := fftIPgo Q wp D k H
    have hEsz' : E.size = 5 * s * 5 ^ k := by rw [hEsz, hN]
    obtain ⟨hsz, hent⟩ := axisLoop_spec Q wp s (5 ^ k) hs (s * 5 ^ k) 0 E hEsz' (by omega)
    have hgo : fftIPgo Q wp D (k + 1) H = axisLoop Q wp s (s * 5 ^ k) 0 E := by
      simp only [fftIPgo, E, s, hG]
    rw [hgo]
    refine ⟨by rw [hsz, ← hN], fun i hi => ?_⟩
    rw [hN] at hi
    rw [hent i hi, if_pos ⟨Nat.zero_le _, by rw [zero_add]; exact grp_lt s _ i hs hi⟩]
    obtain ⟨hdec, hd5⟩ := decomp s i hs
    set b := gbase s (grpOf s i)
    set d := i / s % 5
    have hb4 : b + 4 * s < 5 * s * 5 ^ k := base_lt s _ _ hs (grp_lt s _ i hs hi)
    -- the group of `i`: `b = A·5s + e`
    set A := i / (5 * s)
    set e := i % s
    have he : e < s := Nat.mod_lt _ hs
    have hbAe : b = A * (5 * s) + e := by
      simp only [b, grpOf]; exact gbase_of s _ _ he
    have hAy : ∀ y < 5, (b + y * s) % (5 * s) = y * s + e ∧ (b + y * s) / (5 * s) = A := by
      intro y hy
      have hys : y * s ≤ 4 * s := Nat.mul_le_mul_right s (by omega)
      obtain ⟨h1, h2⟩ := (Nat.div_mod_unique (show 0 < 5 * s by omega) (a := b + y * s) (c := y * s + e) (d := A)).mpr
        ⟨by rw [hbAe]; ring, by omega⟩
      exact ⟨h2, h1⟩
    rw [dft5_cast Q w wp hwp hw5, Nat.mod_eq_of_lt hd5]
    have hL := list5_getD (E.getD b 0) (E.getD (b + s) 0) (E.getD (b + 2 * s) 0) (E.getD (b + 3 * s) 0)
      (E.getD (b + 4 * s) 0) (fun y => E.getD (b + y * s) 0) (by simp) (by simp) rfl rfl rfl
    have hA5 : i / s / 5 = A := by rw [Nat.div_div_eq_div_mul, mul_comm]
    rw [pow_succ, mul_comm (5 ^ k) 5, sum_range_five_mul _ (5 ^ k)]
    apply sum_congr rfl
    intro j hj
    have hj5 := mem_range.mp hj
    have hjs : j * s ≤ 4 * s := Nat.mul_le_mul_right s (by omega)
    rw [hL j hj5, hE (b + j * s) (by rw [hN]; omega), hS, (hAy j hj5).1, (hAy j hj5).2, sum_mul]
    apply sum_congr rfl
    intro z _
    rw [show j * s + e + 5 * s * z = e + s * (j + 5 * z) by ring]
    simp only [dot]
    rw [show (j + 5 * z) % 5 = j by omega, show (j + 5 * z) / 5 = z by omega, hA5, pow_add]
    simp only [d]
    ring

theorem size_axisLoop (Q : ℕ) (wp : Array ℕ) (s : ℕ) : ∀ c m (H : Array ℕ), (axisLoop Q wp s c m H).size = H.size
  | 0, _, _ => rfl
  | c + 1, m, H => by simp only [axisLoop]; rw [size_axisLoop Q wp s c, size_grp5]

theorem size_fftIPgo (Q : ℕ) (wp : Array ℕ) (D : ℕ) : ∀ k (H : Array ℕ), (fftIPgo Q wp D k H).size = H.size
  | 0, _ => rfl
  | k + 1, H => by simp only [fftIPgo]; rw [size_axisLoop, size_fftIPgo Q wp D k]

theorem dft5_lt (Q : ℕ) (hQ : 0 < Q) (wp : Array ℕ) (b a0 a1 a2 a3 a4 : ℕ) : dft5 Q wp b a0 a1 a2 a3 a4 < Q :=
  Nat.mod_lt _ hQ

theorem fftIPgo_lt (Q : ℕ) (hQ : 0 < Q) (wp : Array ℕ) (D : ℕ) : ∀ k ≤ D, ∀ H : Array ℕ, H.size = 5 ^ D →
    (∀ i, H.getD i 0 < Q) → ∀ i, (fftIPgo Q wp D k H).getD i 0 < Q
  | 0, _, H, _, hlt => hlt
  | k + 1, hk, H, hH, hlt => by
    obtain ⟨hN, hG, -⟩ := pow_split D k hk
    have hs : 0 < 5 ^ (D - (k + 1)) := by positivity
    have ih := fftIPgo_lt Q hQ wp D k (by omega) H hH hlt
    have hEsz : (fftIPgo Q wp D k H).size = 5 * 5 ^ (D - (k + 1)) * 5 ^ k := by rw [size_fftIPgo, hH, hN]
    obtain ⟨hsz, hent⟩ := axisLoop_spec Q wp _ (5 ^ k) hs (5 ^ (D - (k + 1)) * 5 ^ k) 0 _ hEsz (by omega)
    intro i
    simp only [fftIPgo]
    rw [hG]
    by_cases hi : i < 5 * 5 ^ (D - (k + 1)) * 5 ^ k
    · rw [hent i hi]; split_ifs
      · exact dft5_lt Q hQ wp _ _ _ _ _ _
      · exact ih i
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; exact hQ

/-- **The in-place DFT** equals the DFT formula, on a table of size `5^D`. -/
theorem fftIP_entry (Q w : ℕ) (hQ : 0 < Q) (wp : Array ℕ) (hwp : ∀ e < 5, wp.getD e 0 = w ^ e % Q)
    (hw5 : w ^ 5 % Q = 1 % Q) (D : ℕ) (H : Array ℕ) (hH : H.size = 5 ^ D) (b : ℕ) (hb : b < 5 ^ D) :
    (fftIP Q wp D H).getD b 0 = (∑ x ∈ range (5 ^ D), H.getD x 0 * w ^ (dot D b x)) % Q := by
  have hM : (H.map (· % Q)).size = 5 ^ D := by rw [Array.size_map, hH]
  have hMget : ∀ x, (H.map (· % Q)).getD x 0 = H.getD x 0 % Q := by
    intro x
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases H[x]? <;> simp [Nat.zero_mod]
  have hlt : ∀ x, (H.map (· % Q)).getD x 0 < Q := fun x => by rw [hMget]; exact Nat.mod_lt _ hQ
  have h1 := (fftIPgo_spec Q w wp hwp hw5 D D le_rfl _ hM).2 b hb
  have h2 := fftIPgo_lt Q hQ wp D D le_rfl _ hM hlt b
  simp only [Nat.sub_self, pow_zero, Nat.mod_one, Nat.div_one, one_mul, zero_add, hMget] at h1
  push_cast [ZMod.natCast_mod] at h1
  unfold fftIP
  rw [← Nat.mod_eq_of_lt h2]
  rw [← ZMod.natCast_eq_natCast_iff']
  rw [h1]
  push_cast
  rfl

theorem fft_size' (Q : ℕ) (wp : Array ℕ) : ∀ D (H : Array ℕ), (fft Q wp D H).size = 5 ^ D := by
  intro D H
  induction D generalizing H with
  | zero => simp [fft]
  | succ D ih => simp [fft, comb, pow_succ, Nat.mul_comm]

theorem getElem_eq_getD (a : Array ℕ) (i : ℕ) (h : i < a.size) : a[i] = a.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- **`fftSafe` is `fft`.** -/
theorem fftSafe_eq (Q w : ℕ) (hQ : 0 < Q) (wp : Array ℕ) (hwp : ∀ e < 5, wp.getD e 0 = w ^ e % Q)
    (hw5 : w ^ 5 % Q = 1 % Q) (D : ℕ) (H : Array ℕ) : fftSafe Q wp D H = fft Q wp D H := by
  unfold fftSafe
  split
  · rename_i hH
    have hsz1 : (fftIP Q wp D H).size = 5 ^ D := by simp only [fftIP]; rw [size_fftIPgo, Array.size_map, hH]
    apply Array.ext
    · rw [hsz1, fft_size']
    · intro i h1 h2
      rw [getElem_eq_getD _ _ h1, getElem_eq_getD _ _ h2, fftIP_entry Q w hQ wp hwp hw5 D H hH i (hsz1 ▸ h1),
        fft_spec Q w wp hwp hw5 D H i (hsz1 ▸ h1)]
  · rfl

end L15
